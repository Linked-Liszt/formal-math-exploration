"""Run forged witnesses through the submitted witness checker, entirely in memory."""
from pathlib import Path

source = (Path(__file__).resolve().parents[1] / "verify.py").read_text()
mutations = [
    ("CDI", "((2,0),(0,2))", "((2,0),(0,1))"),
    ("pinhole", "((0,1),(1,0),r)", "((0,1),(0,0),r)"),
    ("support", "corr(s,(2,3,1,2,1))", "corr(s,(2,3,1,2,2))"),
    ("blind", "y,v = (1,2,1,1,1,2,2,1,1)", "y,v = (2,2,1,1,1,2,2,1,1)"),
]
for name,old,new in mutations:
    assert source.count(old)==1
    ns={"__name__":"mutated"}
    exec(compile(source.replace(old,new), "<forged witness>", "exec"),ns)
    try:
        ns["witnesses"]()
    except AssertionError:
        print(name,"rejected")
    else:
        raise RuntimeError(f"accepted forged {name} witness")
