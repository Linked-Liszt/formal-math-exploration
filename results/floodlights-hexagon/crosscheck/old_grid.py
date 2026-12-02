"""Run the 2026-11-29 referee's actual cell sweep at the new geometry."""

import json
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
old = HERE.parent / "floodlights-ngon/crosscheck/tail.py"
src = old.read_text()
# The old rectangles use directions to the three isolated sites.
for before, after in [
    ("[(3, 1), (4, 3), (4, -1)]", "[(2, 1), (3, 3), (3, -1)]"),
    ("[(3, 0), (-4, -2), (-4, 2)]", "[(2, 0), (-3, -2), (-3, 2)]"),
]:
    assert src.count(before) == 1
    src = src.replace(before, after)
sys.argv = [str(old), "27", "0.86"]
code = {"__name__": "old_grid"}
exec(compile(src, str(old), "exec"), code)
w = json.loads((HERE / "witness.json").read_text())
p = [tuple(F(z, w["scale"]) for z in xy) for xy in w["vertices"]]
assert len(p) == 27 and code["hull"](p) == p
assert [p[i] for i in [0, 12, 13, 14, 26]] == [
    (-3, -2),
    (0, -1),
    (2, 0),
    (0, 1),
    (-3, 2),
]
for pts, y in [(p[1:13], -1), (p[14:26], 1)]:
    assert len(pts) <= 27 / 2
    assert all(x * x + (v - y) ** 2 < F(5, 27**5) ** 2 for x, v in pts)
print("old relaxation excludes actual 27-gon:", code["sweep"]())
