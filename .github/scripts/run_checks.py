#!/usr/bin/env python3
"""Run the checks whose inputs changed since they last passed.

Usage: run_checks.py {python|lean} [--all] [--count]

A check is identified by the git hashes of everything it reads: its own result
folder, any other result folder its script names, and for Lean files the shared
library. Keys of checks that passed are kept in .ci-cache/verified.txt, which the
workflow saves and restores between runs. A check is skipped while its key is in
that file, so a commit that leaves a result untouched does not repeat its
computation. --all ignores the file. --count prints the number of pending checks.

Lean checks load all of Mathlib and some need more memory than a hosted runner
has. Each Lean check carries its measured peak memory. A check that does not fit
the machine is reported as not run and is never recorded as passed, so it runs as
soon as a larger machine is used. lean/VERIFICATION.md records a complete run.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
CHECKS = json.loads((ROOT / ".github/checks.json").read_text())
STORE = ROOT / ".ci-cache/verified.txt"
TIMEOUT = int(os.environ.get("CHECK_TIMEOUT_MINUTES", "30")) * 60


def machine_memory_gb():
    try:
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30
    except (ValueError, OSError):
        return 16.0


MEMORY = machine_memory_gb()
# Largest measured peak a check may have and still be run on this machine.
LIMIT = float(os.environ.get("CHECK_MEMORY_GB", 0.8 * MEMORY))


def git_hash(path):
    return subprocess.run(["git", "rev-parse", f"HEAD:{path}"], cwd=ROOT, check=True,
                          capture_output=True, text=True).stdout.strip()


def python_key(check):
    folders = [check["script"].split("/")[1]] + check["deps"]
    return " ".join(["python", check["script"]] + [git_hash(f"results/{f}") for f in folders])


def lean_plan():
    """Split the Lean work into the library build, the files to check, and what does not fit."""
    modules = CHECKS["lean_library"]
    too_big = {m["name"]: f"needs about {m['peak_gb']:.0f} GB" for m in modules if m["peak_gb"] > LIMIT}
    grew = True
    while grew:  # a module that imports a skipped module cannot be built either
        grew = False
        for m in modules:
            blocked = [i for i in m["imports"] if i in too_big]
            if m["name"] not in too_big and blocked:
                too_big[m["name"]] = f"imports {blocked[0]}"
                grew = True
    library = hashed = git_hash("lean")
    targets = [m["name"] for m in modules if m["name"] not in too_big]
    library_key = " ".join(["lean-library", hashed, "without", ",".join(sorted(too_big)) or "nothing"])
    files, unfit = [], dict(too_big)
    for c in CHECKS["lean"]:
        blocked = [n for n in c["needs"] if n in too_big]
        if c["peak_gb"] > LIMIT:
            unfit[c["file"]] = f"needs about {c['peak_gb']:.0f} GB"
        elif blocked:
            unfit[c["file"]] = f"imports {blocked[0]}"
        else:
            files.append((" ".join(["lean", c["file"], git_hash(c["file"]), library]), c))
    return library_key, targets, files, unfit


def run(name, command, cwd, env=None):
    start = time.time()
    try:
        done = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, errors="replace", timeout=TIMEOUT)
        status, output = ("pass" if done.returncode == 0 else "FAIL"), done.stdout
    except subprocess.TimeoutExpired as stopped:
        output = stopped.stdout or ""
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
        status = "TIMEOUT"
    seconds = time.time() - start
    lines = output.splitlines()
    shown = lines if status != "pass" else lines[-5:]
    print(f"::group::{status} {name} ({seconds:.0f} s)", *shown[-200:], "::endgroup::", sep="\n", flush=True)
    return name, status, seconds


def record(key):
    STORE.parent.mkdir(exist_ok=True)
    with STORE.open("a") as f:
        f.write(key + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("kind", choices=["python", "lean"])
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--count", action="store_true")
    args = parser.parse_args()
    verified = set() if args.all or not STORE.exists() else set(STORE.read_text().splitlines())
    results, unfit = [], {}

    if args.kind == "python":
        keyed = [(python_key(c), c) for c in CHECKS["python"]]
        pending = [(k, c) for k, c in keyed if k not in verified]
        total = len(keyed)
        if args.count:
            print(len(pending))
            return 0
        print(f"{total} checks, {total - len(pending)} unchanged since they last passed, {len(pending)} to run")
        patterns = sorted({p for _, c in pending for p in c["lfs"]})
        if patterns:
            subprocess.run(["git", "lfs", "install", "--local"], cwd=ROOT, check=True)
            subprocess.run(["git", "lfs", "pull", "--include", ",".join(patterns)], cwd=ROOT, check=True)

        def one(item):
            k, c = item
            outcome = run(c["script"], [sys.executable, "-B", c["script"]], ROOT)
            if outcome[1] == "pass":
                record(k)
            return outcome

        workers = int(os.environ.get("CHECK_WORKERS", min(4, os.cpu_count() or 1)))
        with ThreadPoolExecutor(workers) as pool:
            results = list(pool.map(one, pending))
        skipped = total - len(pending)
    else:
        library_key, targets, files, unfit = lean_plan()
        build_library = library_key not in verified
        pending = [(k, c) for k, c in files if k not in verified]
        total = 1 + len(files)
        if args.count:
            print(int(build_library) + len(pending))
            return 0
        print(f"This machine has {MEMORY:.1f} GB of memory and {os.cpu_count()} processors; "
              f"checks measured above {LIMIT:.1f} GB are not run here.")
        print(f"{total} checks fit, {total - int(build_library) - len(pending)} unchanged since they last passed, "
              f"{int(build_library) + len(pending)} to run, {len(unfit)} not run for lack of memory")
        lean = ROOT / "lean"
        if build_library:
            # Lake builds one module per thread; each needs a few GB on top of the shared Mathlib files.
            threads = int(os.environ.get("LEAN_NUM_THREADS") or max(1, min(os.cpu_count() or 1, int((MEMORY - 4.5) // 2.5))))
            env = dict(os.environ, LEAN_NUM_THREADS=str(threads))
            print(f"Building {len(targets)} library modules, {threads} at a time", flush=True)
            start = time.time()
            done = subprocess.run(["lake", "build", "--log-level=warning", *targets], cwd=lean, env=env)
            status = "pass" if done.returncode == 0 else "FAIL"
            results.append(("Lean library", status, time.time() - start))
            if status == "pass":
                record(library_key)
        for k, c in pending:
            if c["needs"]:
                subprocess.run(["lake", "build", "--log-level=error", *c["needs"]], cwd=lean)
            outcome = run(c["file"], ["lake", "env", "lean", f"../{c['file']}"], lean)
            if outcome[1] == "pass":
                record(k)
            results.append(outcome)
        skipped = total - int(build_library) - len(pending)

    failed = [r for r in results if r[1] != "pass"]
    summary = [f"### {args.kind.capitalize()} checks", "",
               f"{skipped} unchanged and skipped, {len(results) - len(failed)} passed, {len(failed)} failed"
               + (f", {len(unfit)} not run for lack of memory." if unfit else "."), ""]
    if results:
        summary += ["| Check | Status | Seconds |", "|---|---|---:|"]
        summary += [f"| `{n}` | {s} | {t:.0f} |" for n, s, t in sorted(results, key=lambda r: (r[1] == "pass", r[0]))]
    if unfit:
        summary += ["", f"Not run on this machine ({MEMORY:.1f} GB of memory). "
                    "A complete run is recorded in `lean/VERIFICATION.md`.", "",
                    "| Check | Reason |", "|---|---|"]
        summary += [f"| `{n}` | {why} |" for n, why in sorted(unfit.items())]
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write("\n".join(summary) + "\n")
    for n, why in sorted(unfit.items()):
        print(f"not run: {n} ({why})")
    for n, s, t in failed:
        print(f"{s}: {n}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
