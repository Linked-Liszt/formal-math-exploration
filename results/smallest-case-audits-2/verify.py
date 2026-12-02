"""Run each per-claim verifier in a clean process; an assertion failure stops the suite."""
from pathlib import Path
import subprocess
import sys
import time
start = time.monotonic()
scripts = sorted(Path(__file__).parent.glob('verify_*.py'))
for script in scripts:
    subprocess.run([sys.executable,'-B',str(script)],check=True)
print(f'{len(scripts)} verifiers completed in {time.monotonic()-start:.1f}s.')
