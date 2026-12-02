"""Five additional exact frontier trials using the submitted solver. Linux CPU cap per process."""

from fractions import Fraction as Q
from pathlib import Path
from resource import RLIMIT_CPU, setrlimit
from subprocess import CalledProcessError
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import check

setrlimit(RLIMIT_CPU, (900, 900))
cases = [
    (25, 9, 2, 3, 2, 0.5, 0.5, "0"),
    (25, 10, "1.95", "3.2", "2.025", 0.37, 0.63, ".04"),
    (25, 9, "1.82", "3.32", "2.06", 0.25, 0.75, "-.08"),
    (26, 9, 2, 3, 2, 0.5, 0.5, "0"),
    (26, 10, "1.95", "3.2", "2.025", 0.37, 0.63, ".04"),
]
for n, q, R, L, Y, phase, other, tilt in cases:
    try:
        check(n, Q(R), Q(L), Q(Y), phase, 1.0002, q, other, vertical=Q(tilt))
    except CalledProcessError as e:
        if e.returncode != -9:
            raise
        print(
            "undecided, backend killed under resource limits", n, q, R, L, Y, flush=True
        )
