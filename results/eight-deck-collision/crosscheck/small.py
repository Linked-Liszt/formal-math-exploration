"""Run from repository root inside the cap. Fresh checkpoint directory per version."""
import collections
import ast
from pathlib import Path
import subprocess
import sys
s=Path(sys.argv[1])
here=Path(__file__).resolve().parent
seven=here.parents[1]/"seven-deck-collision"/"crosscheck"
# The previous referee's full-word oracle uses 32-bit word masks. Its length
# guard and half-weight array can both be extended through 32 without changing
# any enumeration or fingerprint logic. Build the adaptation in scratch.
raw=(seven/"allwords.cpp").read_text()
assert raw.count(">,16>")==1 and raw.count("n>30")==1
extended=s/"allwords32.cpp"
raw=raw.replace(">,16>",">,17>").replace("n>30","n>32").replace("int mod=8","int mod=32")
needle="    for(int ones=0;ones<=n;ones++)"
assert raw.count(needle)==1
extended.write_text(raw.replace(needle,
    "    #pragma omp parallel for collapse(2) schedule(dynamic) num_threads(4) "
    "reduction(+:visited,decks,pairs,reduced)\n"+needle))
for src,name in [(extended,"allwords"),(here.parent/"census.cpp","submitted")]:
    subprocess.run(["g++","-std=c++20","-O3","-fopenmp",str(src),"-o",str(s/name)],check=True)
out=s/"small";out.mkdir(exist_ok=True)


def submitted_counts(command):
    hist=collections.Counter()
    with subprocess.Popen(command,stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            if line.startswith("PAIR "): hist[len(line.split()[1])]+=1
    assert proc.returncode==0
    return hist


for k,top in [(3,23),(4,26),(5,30),(6,32)]:
    diffs=out/f"d-{top}-{k}"
    subprocess.run([s/"ladder",str(top),str(k),diffs],check=True)
    # Core lengths of every solution at once. Bound disk use on short orders.
    file=out/f"reduced-{top}-{k}"
    if not file.exists():
        with (out/"input").open("wb") as f:
            for q in diffs.glob("*.ok"):f.write(q.read_bytes())
        with (out/"input").open("rb") as inp,(out/"fill.log").open("w") as log:
            with subprocess.Popen([s/"fill",str(k)],stdin=inp,stdout=subprocess.PIPE,stderr=log) as p:
                hist=collections.Counter(len(line.split()[0]) for line in p.stdout)
            assert p.returncode==0
        file.write_text(str(dict(hist)))
    core=ast.literal_eval(file.read_text())
    for n in range(k,top+1):
        row=out/f"{n}-{k}.tsv"
        total=sum(v*(n-m+1)*2**(n-m) for m,v in core.items() if m<=n)
        if row.exists():
            _,_,_,_,padded,reduced=map(int,row.read_text().split())
            assert padded==total and reduced==core.get(n,0)
            continue
        # Submitted implementation emits a reduced pair per line, plus DONE.
        sub=submitted_counts([s/"submitted",str(n),str(k)])
        raw=subprocess.check_output([s/"allwords",str(n),str(k)],text=True)
        nn,kk,words,decks,pairs,reduced=map(int,raw.split())
        assert (nn,kk,words)==(n,k,2**n)
        assert reduced==sub[n]==core.get(n,0) and pairs==total,(n,k,sub,reduced,pairs,total)
        row.write_text(f"{n}\t{k}\t{words}\t{decks}\t{pairs}\t{reduced}\n")
    print("compared",k,top,flush=True)
