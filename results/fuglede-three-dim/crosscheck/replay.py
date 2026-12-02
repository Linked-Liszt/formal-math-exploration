"""Replay the submitted proofs using the submitted serializers, in referee scratch."""
import os
import sys
from pathlib import Path

result = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(result))
import certify
import certify_lift
import certify_profiles
import certify_triples

scratch = result.parents[1] / ".scratch/referee-fuglede-three-dim"
scratch.mkdir(exist_ok=True)
os.chdir(scratch)
for module in (certify, certify_lift, certify_profiles, certify_triples):
    module.SCRATCH = scratch
certify.spectral_control()
for case in certify.CASES:
    certify.run_case(*case, False)
certify_triples.run(False)
certify_profiles.positive()
for k, h in ((7, 7), (8, 9)):
    for mask in certify_profiles.masks(13, k):
        certify_profiles.certify(mask, h, False)
certify_lift.run(False)
