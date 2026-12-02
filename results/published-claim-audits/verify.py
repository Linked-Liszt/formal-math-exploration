"""Run the four standalone standard-library verifiers in order."""
from pathlib import Path
from runpy import run_path

if __name__ == '__main__':
    for item in ('radon','hexagon','alignment','phase'):
        print(item, flush=True)
        run_path(str(Path(__file__).parent/item/'verify.py'),run_name='__main__')
