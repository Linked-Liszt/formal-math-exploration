"""Cold replay of all scan-set certificates and measurement controls. Under 6 GB.
Use the repository tools Python (numpy, sympy, python-flint); several minutes.
"""
from pathlib import Path
import subprocess
import sys
from certificate import LONG_WINDOW, ROBUST_SIX, certify, orbit_representatives
import nine
from eight import check


def main():
    for n,m,d in [(6,4,3),(7,4,4),(8,5,3),(10,6,3)]:
        window = ROBUST_SIX if n==6 else LONG_WINDOW[:n]
        for t in orbit_representatives(n,m):
            print(f"certifying n={n}, T={t}, degree={d}",flush=True)
            if not certify(window,t,d):
                raise ArithmeticError("insufficient modular rank")
    for t in orbit_representatives(9,5):
        print(f"certifying n=9, T={t}, degree=4",flush=True)
        if not nine.check(LONG_WINDOW[:9],t):
            raise ArithmeticError("incomplete quartic certificate")
    if not check():
        raise ArithmeticError("incomplete quintic certificate")
    subprocess.run([sys.executable,str(Path(__file__).with_name("reference")/"test_scan.py")],
                   check=True)


if __name__ == "__main__":
    main()
