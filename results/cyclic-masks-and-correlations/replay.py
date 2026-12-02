"""Replay C++ exhaustions and census, with resumable source-keyed checkpoints.

Run through lean/capped.sh -m 6G. Requires Python 3 and a C++20 compiler.
"""
import argparse
import hashlib
import os
import subprocess
from pathlib import Path

from verify import ROOT, profile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scratch", type=Path, required=True)
    args = parser.parse_args()
    scratch = args.scratch.resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    os.environ["TMPDIR"] = str(scratch)

    def compile_source(name):
        source = ROOT / (name + ".cpp")
        key = hashlib.sha256(source.read_bytes()).hexdigest()[:20]
        directory = scratch / (name + "-" + key)
        directory.mkdir(exist_ok=True)
        executable = directory / name
        subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", source,
                        "-o", executable], check=True)
        return executable

    def run(executable, *params):
        out = executable.parent / ("run-" + "_".join(map(str, params)) + ".txt")
        if not out.exists():
            result = subprocess.check_output([executable, *map(str, params)], text=True)
            tmp = out.with_suffix(".partial")
            tmp.write_text(result)
            tmp.replace(out)
        return out.read_text()

    def positive(text, n, k, prefix):
        fields = text.strip().split()
        assert fields[:len(prefix)] == prefix
        s = set(map(int, fields[len(prefix):]))
        assert len(s) == k and all(0 <= i < n for i in s)
        c = profile(s, n)
        assert c[0] == k and max(c[1:])-min(c[1:]) == 1

    a = compile_source("ads54")
    positive(run(a, 25, 15, -1), 54, 25, ["FOUND"])
    records = []
    for k, w in [(21, 12), (27, 14), (27, 15), (27, 16)]:
        records.extend(run(a, k, w, i) for i in range(8))
        print("period 54", k, w, "complete", flush=True)

    independent = compile_source("parity54")
    assert run(independent) == (ROOT / "parity54.log").read_text()
    print("independent period-54 exclusion reproduced", flush=True)

    b = compile_source("ads55")
    assert "passed" in run(b, "--control")
    for k in (2, 3):
        positive(run(b, k, 0, 1), 55, k, ["FOUND", str(k)])
    for k, chunks in [(24, 64), (25, 4), (26, 1)]:
        records.extend(run(b, k, i, chunks) for i in range(chunks))
        print("period 55", k, "complete", flush=True)
    assert "".join(records) == (ROOT / "ads.log").read_text()

    c = compile_source("census32")
    rows = "".join(run(c, k) for k in range(17))
    assert rows == (ROOT / "census.txt").read_text()
    print("All search chunks and census rows reproduced.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
