# Method, limits and search record

## Where the eight-direction argument changes

Deleting a direction already imports the project's seven-direction bound $n\ge10$. There is also a direct shortcut at nine: moments through degree seven vanish, so exposed-vertex positivity gives cubic evaluation rank at most eight. Two independent cubics then give the contradiction in §5 of the [seven-direction proof](../seven-direction-ghost/NOTES.md). The argument in this folder handles all three sizes independently of that bound.

| Points per colour | First $d$ with $\dim V_d>n$ | What degree seven gives | What kills $M_8$ |
|---:|---:|---|---|
| 9 | 3 (10 monomials) | $r_3\le8$ | A cubic through both colours |
| 10 | 4 (15 monomials) | $r_3\le9$, so a cubic still exists | The cubic relation and full rank of $H_3(P_8)$ |
| 11 | 4 | $r_3\le10$; a cubic may be absent | Either the cubic relation or $\operatorname{rank} H_4(M_8)\le2$ |
| 12 | 4 | Full cubic rank is compatible with a ghost | With $r_3=10$ the upper rank bound is four; the known product attains it |

Here $r_j$ is the evaluation rank on the full support. The vertex proof at degree three uses $lq^2$ of degree seven. At degree four its analogue needs degree **nine**. Once degree eight vanishes, ordinary squares suffice: the $15-n$ quartics through one colour pass through both. For $n\le11$ this gives at least four and controls the gcd. With only two quartics, Bézout still permits a cubic component bearing the entire support. Simply comparing 16 to $2n$ misses this possibility.

The seven-direction parity trick uses the all-odd seventh binomial row. For degree eight, entries such as $\binom81=8$ preclude reducing the normalized coefficients directly modulo two. In an exploratory 2-adic version, even modulus 16 left 512 of 7,680 unnormalized coefficient residues for the balanced $(4,2,2)$ profile without a full cubic-rank certificate. Modulus 32 succeeded for that profile. The prime three gives a much shorter certificate for every profile. The *middle* rank estimate is also essential for the proof as written: at eleven there need not be a cubic to supply an annihilator.

The largest size excluded is eleven. For the known twelve-point product $M_8$ is nonzero: its exponential generating function is the product of $1-\exp(t(aU+bV))$ over the eight factors, with leading coefficient $t^8P_8$. Thus Lemmas 2 and 4 force $r_3=10$ and middle rank exactly four in this example. A claim that degree eight always vanishes at twelve, or that the middle matrix always has rank five, would contradict this witness.

## Exact finite searches for smaller examples

For each square of lattice sites $[0,N-1]^2$, all primitive directions were represented by $a>0$ or $(a,b)=(0,1)$. Generate all unordered sets of eight with $\sum a<N$ and $\sum |b|<N$. These are necessary width tests: modulo two, the support mask is divisible in the Laurent ring by every $X^aY^b-1$ (zero sum in each line coset). Primitive directions give prime binomials by a unimodular change of exponents, and distinct directions give nonassociates. The widths of the product add, by multiplication of extremal coefficients in a domain. Shifting the binomials to nonnegative exponents, every possible quotient fits a rectangle of $N-\sum a$ by $N-\sum |b|$ sites. This is the unrestricted binary quotient in the box; it includes masks from non-product ghosts and either colour symmetry. Each target support would have Hamming weight 18, 20 or 22.

| $N$ | Admissible eight-sets | Square-symmetry representatives | Nonzero binary quotients covered | Masks of weights 18 / 20 / 22 | Elapsed |
|---:|---:|---:|---:|---|---:|
| 13 | 2,894 | 743 | 87,243 | 0 / 0 / 0 | 0.025 s |
| 14 | 15,162 | 3,839 | 37,261,207 | 0 / 0 / 0 | 2.562 s |
| 15 | 65,197 | 16,389 | 71,882,940,267 | 0 / 0 / 0 | 0.300 s direction enumeration + 2.602 s C++ mask test |

Times are single-process wall times, excluding compilation. The $N=15$ enumeration timing includes counting rectangle sizes. The original direct Python loop for side 15 terminated before completion; the last row is from a separate completed C++ search. Side 16 was sized only (238,336 admissible direction sets, 59,759 representatives, 574,869,131,817,883 nonzero quotient choices); no mask exclusion is claimed for that side.

For sides 13 and 14 the script follows the earlier Gray-code search. For side 15 it supplies direction representatives to the C++ helper. Let $s_y=\sum|b|$ and split the quotient after its lowest $c=\lfloor(N-s_y)/2\rfloor$ rows. Independently enumerate both halves. Rows below $c$ of the output depend only on the lower half, and rows at or above $c+s_y$ depend only on the upper half. Bucket each half by the weight in its own exclusive rows. A pair whose two exclusive weights sum to more than 22 cannot yield any target. Compute the full XOR and population count for all remaining pairs. This tested 4,638,559,718 pairs including all-zero quotients, one per representative. No colouring step was needed. The binary ring permits extra masks; absence of a target mask excludes a witness in that square. The unrestricted lower bound comes from the proof.

Reproduction from the repository root, with the C++ helper specialized to side 15:

```bash
lean/capped.sh -m 6G bash -s <<'SHRUN'
set -eu
mkdir -p .scratch/ghost8
export TMPDIR="$PWD/.scratch/ghost8"
d=results/eight-direction-ghost
uv run --no-project python "$d/search_box.py" --side 13
uv run --no-project python "$d/search_box.py" --side 14
uv run --no-project python "$d/search_box.py" --side 15 --directions-only > "$TMPDIR/dirs15.txt"
g++ -O3 -march=native -std=c++20 "$d/box15.cpp" -o "$TMPDIR/box15"
"$TMPDIR/box15" < "$TMPDIR/dirs15.txt"
SHRUN
```

There was no separate unbounded search of symmetric colourings or of lattice cubics. The conic chord maps already exclude conic examples at any size, and the cubic annihilator excludes the needed first moment at the target sizes. The unrestricted proof and the known matching upper bound ended the search for a new eight-direction construction.

## Further directions and exact arithmetic

For nine and ten directions, extra prime-power calculations extend the same method. A cubic through the support imposes $r_5=15$ and $r_6=18$ at the sizes where those ranks are used. This gives a contradiction once the tenth or twelfth moments, respectively, vanish. The twelfth moment for ten directions can include an irreducible quadratic; requiring twelve rational factors would leave a gap. The finite check includes every primitive quadratic residue. [Proof, Lemmas 8–10](PROOF.md)

In the table, each triple is a normalized multiplicity profile modulo two. The entries after it give the last modulus used and the number of coefficient tuples tested at that last precision. Earlier certified residue classes are pruned. For degree twelve, a tuple is a product-residue and quadratic-residue pair. Run the full certificate using the README command with `--extensions`. The recorded run took 6.929 s for all degrees and all three upper-bound witnesses on one core.

| Degree | Profile, final modulus, final tuples |
|---:|---|
| 9 | (4,4,1) 4 / 4 · (4,3,2) 16 / 1,536 · (3,3,3) 2 / 1 |
| 10 | (5,5,0) 4 / 4 · (5,4,1) 4 / 4 · (5,3,2) 16 / 3,840 · (4,4,2) 16 / 3,456 · (4,3,3) 32 / 150,528 |
| 11 | (5,5,1), (5,4,2), (5,3,3), (4,4,3), each 2 / 1 |
| 12 | (5,5,0) 4 / 16 · (5,4,1) 4 / 16 · (5,3,2) 4 / 32 · (4,4,2) 16 / 4,608 · (4,3,3) 8 / 1,152 |

Exploratory prime screens tested balanced octics at 2, 3, 5, 7, 11 and 13, and degrees nine and ten at 2, 3, 5 and 7. For example, modulo three the split nonic had four balanced residue products for which the entire scaled matrix vanished. Lifting the $(3,3,3,0)$ profile to modulus 81 still left cases without certified quartic rank five. For the split decic, a further test modulo eleven also failed to certify quartic rank five. These were direction-form experiments; no coordinates or ghosts were enumerated in them. Exploratory timings were not retained. Only the complete certificates in the verifier enter the proof.

At nine views, $n=15$ is the first unresolved size: $L(V_8)=0$ allows $r_4=15$, so a quartic relation need not be available. At ten views, $n=18$ and $r_4=15$ allow middle rank six, consistent with the decic rank lemma. Also, an argument forcing a cubic and vanishing through degree twelve would give only $n\ge18$. Further progress would require another constraint in those cases. The remaining candidate sizes are 15–18 and 18–20 respectively.

## Source check

Read the definition and Theorem 2.2 on the Alpers–Larman arXiv HTML page and the size convention and Figure 12 caption in the Alpers–Gritzmann HTML survey. Ghiglione's Table 3.1 directions are transcribed in the project's witness checker and attributed in the earlier external audit. We independently expanded the eight-, nine- and ten-direction rows and checked the full histograms. The prior published intervals located were $[9,12]$, $[10,18]$ and $[11,20]$. [Alpers–Larman](https://arxiv.org/html/1406.0781v3#S2) · [Alpers–Gritzmann](https://arxiv.org/html/1809.06141#S8.SS1) · [Ghiglione](https://mediatum.ub.tum.de/doc/1453778/882647.pdf) · Project audit

Searched for “smallest switching components eight directions Alpers Gritzmann 8 discrete tomography improved bounds” and the quoted “switching components” / “smallest” / “eight directions” with lattice, arXiv, Lean, proof and 2025–2026. No later improvement was located. Neither local catalogue copy (`.scratch/sc/CONTENTS.md`, `.scratch/sc/README.md`) matched `tomograph|switching component|Tarry|eight.direction|X.rays` case-insensitively. The earlier audit and its citation limitations still apply. This is a priority screen, and independent checking of the mathematics is outstanding.
