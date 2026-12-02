# Recorded check

The automated checks of this repository do not run this result's computation. In pure Python its check ran for 21 minutes on the machine that produced it, and the complete replay needs a compiled helper. This file records one complete local run in its place. It is a record, and the commands below let anyone repeat it.

| | |
|---|---|
| Outcome | exit status 0 |
| Wall time | 9 min 29 s |
| Peak memory | 698 MiB |
| Environment | Linux x86_64; Python 3.12.14; g++ (Ubuntu 15.2.0-16ubuntu1) 15.2.0 |
| Recorded | 2026-12-01 |
| Files covered | 27 (every file in this folder except Markdown) |
| Digest of those files | `ce006fba3508f12d291513e5a868830e13995793ac0418f5c291d2d83743f0c4` |
| Output | 55 lines, SHA-256 `e30d258eaa0c5a849e9616ad9790acef938442a3d67797bba607e9ce176d070f` |

The export of this repository fails if any covered file differs from the recorded digest, so this record always describes the files beside it.

## Commands

Run from this folder, with `BUILD` set to an empty scratch directory.

    g++ -std=c++17 -O3 graph.cpp -o "$BUILD/graph"
    FLOOD_GRAPH="$BUILD/graph" python3 -B replay.py

## Last lines of output

    51 51 2 3 2 0.5 1.002 1 1078 excluded
    52 52 2 3 2 0.5 1.002 1 1093 excluded
    53 53 2 3 2 0.5 1.002 1 1172 excluded
    54 54 2 3 2 0.5 1.002 1 1184 excluded
    55 55 2 3 2 0.5 1.002 1 1225 excluded
    56 56 2 3 2 0.5 1.002 1 1308 excluded
    57 58 2 3 2 0.5 1.002 1 1323 excluded
    59 60 2 3 2 0.5 1.002 1 1422 excluded
    61 62 2 3 2 0.5 1.002 1 1515 excluded
    63 64 2 3 2 0.5 1.002 1 1627 excluded
    65 66 2 3 2 0.5 1.002 1 1737 excluded
    67 68 2 3 2 0.5 1.002 1 1855 excluded
    69 71 2 3 2 0.5 1.002 1 1923 excluded
    72 74 2 3 2 0.5 1.002 1 2100 excluded
    75 77 2 3 2 0.5 1.002 1 2284 excluded
    78 80 2 3 2 0.5 1.002 1 2476 excluded
    81 84 2 3 2 0.5 1.002 1 2676 excluded
    85 88 2 3 2 0.5 1.002 1 2966 excluded
    89 93 2 3 2 0.5 1.002 1 3252 excluded
    94 98 2 3 2 0.5 1.002 1 3642 excluded
    99 103 2 3 2 0.5 1.002 1 4056 excluded
    104 109 2 3 2 0.5 1.002 1 4492 excluded
    uniform exclusion 110 2 3 2 3.61 3.609 0.513 3 cap 24
    excluded below the tail: [] and all sizes from 27
    actual-vertex exclusion: 27 vertices, 4787 rational targets
