"""Check the exact row and column conditions of Check.lean's Balanced predicate."""

from pathlib import Path
import sys


def verify(path):
    rows = [line.split() for line in path.read_text(encoding="ascii").splitlines()]
    if len(rows) != 3 or any(len(row) != 3 for row in rows):
        raise ValueError("expected a 3 by 3 table")
    for triple in [*rows, *zip(*rows)]:
        if sorted(triple) != ["0", "1", "2"]:
            raise ValueError(f"invalid assignment or unbalanced column: {triple}")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.txt")
    verify(path)
    print("Verified three bijective assignments and three bijective columns.")
