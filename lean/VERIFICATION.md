# Recorded Lean run

Every Lean file here loads all of Mathlib, and a few need more memory than a hosted machine provides. The automated checks therefore run only the files that fit the machine they are on, and report the others as not run. This file records one complete local run: the whole library, then every Lean file under `results/`.

| | |
|---|---|
| Outcome | exit status 0, 0 errors |
| Result files checked | 77 |
| Axiom reports | 741, none depending on `sorryAx` |
| Wall time | 14 min 48 s |
| Peak memory of one process | 17.7 GiB |
| Environment | Linux x86_64; Lean 4.37.0-rc1 (the pinned toolchain) |
| Recorded | 2026-12-01 |
| Files covered | 220 (this folder and every `results/*/*.lean`) |
| Digest of those files | `08882b2f641a5e52867f87e40bb8ab8485d5aa91893097b8610a6ac485b2b613` |
| Output | 1874 lines, SHA-256 `ef89eb891d1b78a16f6c3cb49781a96723bc9070ba71194b8f340f452b8e0a63` |

The export of this repository fails if any covered file differs from the recorded digest, so this record always describes the files beside it.

## Commands

Run from this folder.

    lake exe cache get
    bash check_all.sh

## Files measured above 6 GB

Peak resident memory in GB, measured one file at a time. Other files peak between 4 and 6 GB.

| File or module | Peak |
|---|---:|
| `XrayMath.Rounding.Noise` | 17.7 |
| `results/proof-gap-audits/Check.lean` | 10.0 |
| `results/eight-deck-collision/Check.lean` | 9.1 |
| `results/cyclic-masks-and-correlations/Check.lean` | 7.7 |
| `results/permutation-xray-adjacent/Check.lean` | 6.8 |

## Last lines of output

    Checking ../results/xpcs-log-lag-schedules/Check-golden.lean
    'GoldenLag.orderedBinBound' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GoldenLag.goldenBinBound' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GoldenLag.ceilingHits' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GoldenLag.integerSchedule' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GoldenLag.belowGolden' depends on axioms: [propext, Classical.choice, Quot.sound]
    Checking ../results/xpcs-log-lag-schedules/Check.lean
    'schedule_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
    'schedule_card' depends on axioms: [propext, Classical.choice, Quot.sound]
    'density' depends on axioms: [propext, Classical.choice, Quot.sound]
    'witness_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
    'witness_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
