# Mathematical tools

| need | tool | invoke |
|---|---|---|
| SAT with a proof log | Kissat 4.0.4 (built from source), CaDiCaL 3.1, CryptoMiniSat 5.18 | `kissat in.cnf proof.drat`, `cadical`, `cryptominisat5` |
| independent check of a SAT refutation | drat-trim (built from source) | `drat-trim in.cnf proof.drat` prints `s VERIFIED` |
| SAT, SMT, constraint and integer programming from Python | python-sat, z3-solver, OR-tools CP-SAT, PySCIPOpt, highspy | `python` 3.12 |
| integer and linear programming | SCIP 10.1, GLPK 5.0 | `scip`, `glpsol` |
| isomorph-free enumeration, graph automorphisms | nauty 2.9.3 (`geng`, `shortg`, `labelg`, `dreadnaut`), pynauty, bliss | |
| Gröbner bases, elimination, primary decomposition | Singular 4.4.1 | `Singular -q` |
| exact polynomial and integer arithmetic | python-flint, sympy, galois (finite fields), PARI/GP 2.19 | `python`, `gp -q` |
| groups | GAP 4.16 | `gap -q` |
| polyhedra, lattice points, Hilbert bases | Normaliz 3.11, 4ti2, lrslib, cddlib | `normaliz`, `4ti2-*`, `lrs` |
| numerical algebraic geometry (root counts by homotopy and monodromy) | Julia 1.13 with HomotopyContinuation.jl and Oscar (first `using Oscar` takes about a minute) | `julia` |
| numerics | numpy, scipy, mpmath, networkx | `python` |

Smoke test run at install: a pigeonhole refutation by Kissat verified by drat-trim, and rejected with a deliberately
wrong proof; `geng 6` gives 156 graphs; Singular, GP, GAP, z3, CP-SAT, flint and pynauty each returned a known value.

Rules for runs that use these tools:
- A solver's "UNSAT" or "infeasible" is not a proof by itself. For SAT, keep the CNF generator, the CNF's checksum
  and a drat-trim verdict; for integer programming, either re-derive the bound by an independent exact method or say
  that it rests on floating-point branch and bound. A floating-point root count is evidence, not a theorem.
- Say in the README which tool and version produced each number, and give the exact command.
