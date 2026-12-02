# Notes: five 36° floodlights on a convex pentagon (lead PCL-02)

This attempt was made by claude-opus-5-5 at xhigh effort, 2026-11-29. Sources were read on 2026-11-29 unless stated. No PDF is stored in the repository. Fetched copies were kept in the git-ignored `.scratch/five-floodlights/dl/`.

## 1. What the literature says the problem is

**The open problem, as posed.** Contreras, Czyzowicz, Fraiji and Urrutia state the question of O'Rourke, Shermer and Streinu (CCCG 1995, pp. 151–156), reference [6] in their CCCG 1998 paper, as follows:

> Given a convex polygon $P$ of $n$ vertices and a set of $k\le n$ vertex floodlights, each of angle $\pi/k$, placed one per vertex, can the lights always be oriented to fully illuminate $P$?

* **General $k$:** [6] proved the answer is negative.
* **Small $k$:** "the question remains open for small values of $k$ ($k=4$, $k=5$)".
* **$k=4$:** [6] showed that four $\pi/4$ lights suffice for any quadrilateral. Ismailescu (then "to appear") extended this to every convex polygon.
* **Their own results:** three $\pi/6$ lights suffice for every triangle (Brocard point), and three $\pi/4$ lights for every quadrilateral.

I read the whole 3-page paper: [CCCG 1998 PDF](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf).

**Fraiji's thesis.** Fraiji, M.C.S. thesis, University of Ottawa, April 1999 (supervisor Urrutia; [record](https://ruor.uottawa.ca/items/0249276e-f2b3-496d-bb7f-1c29c77d29cc), [hdl 10393/8455](http://hdl.handle.net/10393/8455), doi 10.20381/ruor-7318). I read the scanned pages of Ch. 6 (pp. 106–109 and 116) and the Conclusion (p. 117). Chapter 6 lists the [6] questions:

* **Q0:** apertures summing to $\pi$, $k\le n$, assigned to distinct vertices. Answer NO, by [6].
* **Q1:** equal apertures $\pi/k$, $k\le n$, distinct vertices. NO for general $k$ ([6]); YES for $k=2$ (two $\pi/2$ lights at the ends of an edge) and $k=3$ (Urrutia).
* **Q3:** $k=n$, one $\pi/n$ light at every vertex. NO: [6] found an $n$-gon that cannot be covered. Figure 6.1 is a schematic with five labelled vertices, but the text says "$n$ vertices". Read with Urrutia's "$m>1000$" and the 1998 statement that $k=5$ is open, the [6] example is a large-$n$ construction, not a pentagon.
* **Q4 (the thesis's own theorem):** every cocircular convex $n$-gon can be illuminated by any $k\le n$ vertex floodlights whose apertures total $\pi$. Hence every cocircular pentagon, the regular one included, is a YES case. I read the statement, not the proof.
* Cones are closed.

**The pentagon question is the case $k=n=5$** of Q1, which is Q3 at $n=5$. A counterexample pentagon would answer $k=5$ negatively. A positive answer for pentagons would not settle $k=5$ for $n>5$, where one also chooses which 5 vertices carry lights.

**Urrutia's open-problem page.** [Floodlight illumination problems](https://www.matem.unam.mx/~urrutia/openprob/Floodlights/) is undated; its contact block is from Urrutia's Ottawa years, so late 1990s. It says:

* Urrutia proved that any three apertures summing to $\pi$ illuminate any convex polygon as vertex floodlights.
* [6] proved this fails for $m$ apertures summing to $\pi$ when $m$ is large ("in their proof $m$ is greater than 1000").
* [6] posed: find the smallest $m$ for which some $m$ apertures summing to $\pi$ fail on some convex polygon with at least $m$ vertices. "Even the case of four $\pi/4$- or five $\pi/5$-floodlights remains open! I still hope that $m>4$."
* It also asks for the least total aperture that always suffices. $2\pi$ suffices, by Bose et al.

**Ismailescu (2008).** Periodica Math. Hungarica 57(2), 177–184, doi [10.1007/s10998-008-8177-3](https://doi.org/10.1007/s10998-008-8177-3). The Springer page returned a bot challenge, so the paper was not read. The zbMATH review (Zbl 1199.52005, E. Hertel, via the zbMATH API) says: every convex $n$-gon with $n\ge4$ can be illuminated by four $45°$ vertex floodlights, and "the question for which $k>4$ every convex $n$-gon ($n\ge k$) can be illuminated by $k$ $\alpha$-vertex-floodlights with $\alpha=180°/k$ remains open." Its reference list adds O'Rourke, *Open problems in the combinatorics of visibility and illumination*, Contemp. Math. 223 (1998), 237–243. I did not read that.

**Urrutia's survey.** In [Art gallery and illumination problems, book draft](https://www.matem.unam.mx/~urrutia/ArtBook.html/Completo.pdf), Problem 5.0.1 and its proof state the three-light theorem with "sizes at most $\alpha_1,\alpha_2,\alpha_3$, no more than one per vertex". There is no mention of $\pi/5$.

**Newer work.** Alegría, Mantas, Papadopoulou, Savić, Seara, Suderland ([arXiv 2304.11429](https://arxiv.org/abs/2304.11429); ESA 2021; Algorithmica 2026; background section read in the HTML version) treat the *Brocard* problem. There each floodlight is aligned with an edge and one minimises the common aperture. That is a different problem. They cite Ismailescu but claim nothing about $\pi/5$.

**Resolution search (2026-11-29).**
* Semantic Scholar citation lists:
  * O'Rourke–Shermer–Streinu 1995: 4 citing works (Urrutia's 2000 handbook chapter, Ismailescu 2008, and two unrelated 2002/2005 papers).
  * Ismailescu 2008: 1 citing work (Alegría et al.).
  * Fraiji 1999: none.
* arXiv API, all fields "floodlight": 33 hits from 2012–2026. Only Alegría et al. is relevant.
* Web searches combining "vertex floodlights", "π/5", "five floodlights", "one per vertex", "pentagon", "Ismailescu", "O'Rourke Shermer Streinu".

Nothing settles $k=5$ or the pentagon case. The original 1995 paper is not online and was not read. Its claims are known here only through Fraiji, Contreras et al., and Urrutia's page.

**The lead (PCL-02) against the sources.** The lead is a correct pointer:
* The "four 45° for quadrilaterals" case is O'Rourke–Shermer–Streinu 1995. Ismailescu 2008 extends it to all $n\ge4$, at four chosen vertices.
* The open question in the source is $k=5$ for all $n\ge5$. The pentagon is its $n=5$ slice, as the lead says.

I did not check the lead's claim about three edge-aligned 54° lights for pentagons (Alegría et al.). Contreras et al. and Fraiji conjecture three edge-aligned lights of $(n-2)\pi/(2n)$ each.

## 2. Computations

The scratch code is in `.scratch/five-floodlights/` (git-ignored; C in `src/`, Python in `py/`) and is not a deliverable. The deliverable `verify.py` re-checks every exact claim from the data it contains.

**Decision procedure (double precision; C).** For a pentagon $P$ and aperture $a$, a branch-and-bound runs over the five start angles $\theta_i\in[0,\beta_i-a]$.
* For a box of angles it tests the midpoint aiming for coverage.
* It refutes the box if even the enlarged wedges $[l_i,u_i+a]$ leave a point uncovered.
* Coverage is tested by clipping $P$ against the 32 sign patterns of the open half-planes outside the wedges.
* $\gamma(P)$, the least common aperture, comes from bisection on $a$.

Caveat: this is floating point. "Covered" ignores slivers of relative area $<10^{-13}$, and "not covered" witnesses are centroids. Every claim used in the README was re-checked exactly in `verify.py`.

**Pentagons, search for large $\gamma$.**
* Hill-climbing on vertex positions with the B&B value: 3 runs (`opt2`), 4 runs (`opt3`), 1 run (`opt3` single) and 2 runs (`opt4`), each 600–1500 proposals.
  * Final values (bisection to 0.001–0.002°): 31.761, 31.753, 31.808, 31.790, 31.732, 31.759, 31.756, 31.769, 31.774, 31.611°.
  * The maximisers are different shapes with similar values. Examples of interior angles: (93.6, 101.5, 121.7, 121.7, 101.5), (92.6, 99.0, 102.2, 135.5, 110.6), (100.9, 136.4, 108.4, 92.1, 102.3).
* Regular pentagon: $\gamma\in(31.5°,31.6°]$; Nelder–Mead gives 31.614° with a symmetric pinwheel aiming.
* Random pentagons (300, Nelder–Mead estimate): at most about 33°. Nelder–Mead overestimates; B&B lowered such values by up to 4°.
* An earlier Nelder–Mead-based climb was abandoned because optimiser noise inflated its values.

**Degenerate families.** 600 shapes, `degen.txt` in scratch, 150 per family:
* quadrilateral plus a vertex pushed out of an edge by $10^{-3}$ to $3\cdot10^{-2}$;
* a corner of a quadrilateral cut at scale $10^{-3}$ to $5\cdot10^{-2}$;
* random pentagons squashed by a factor 0.05, 0.15 or 0.3;
* a triangle plus two near-edge vertices.

Results:
* B&B at exactly 36° covered 597 of 600. The other 3, and 5 more that a smaller budget left undecided, are covered by slider configurations needing at most 30.6°.
* Where bisection decided $\gamma$, the largest value was 28.2°.

**Hexagons and heptagons ($n$ lights of $\pi/n$).** The same climber with $n=6$ (aperture 30°) gave 28.10, 28.01, 28.17 and 27.95° over 4 runs. With $n=7$ (25.71°) it gave 22.74 and 23.13° over 2 runs. No counterexample, and the ratio $\gamma/(\pi/n)$ was not monotone in $n$ in these short runs: 0.88, 0.94, 0.90. An $n=4$ run and a third heptagon and $n=8$ runs were stopped without output. These runs are short and say little about the crossover $n$ of O'Rourke–Shermer–Streinu.

**Slider construction (Theorem 2 / Corollary 4).**
* Random-restart local search over the five sliders, with the mixed constraint, minimising the largest aperture:
  * 200 random pentagons: at most 34.41°.
  * Adversarial climb maximising that minimum (`slideopt`, 4 runs, 600 steps): 35.91, 35.95, 35.83, 35.67°, with sliders within 0.05 of the vertices.
* Greedy chain from a frozen $p_{j_0}=V_{j_0}$:
  * 2,818 random pentagons: success for some $j_0$ in every case; every $j_0$ worked in 2,672. The best-$j_0$ final aperture was at most 29.08°.
  * Adversarial (`chainopt`, 16 runs of 20,000 steps): at most 35.975°.
* The sign of the aperture transfer at a shared slider: negative in 69% of 100,000 random moves. Neither sign holds always.
* `verify.py` [3b] repeats a short slider search in Python and certifies 294 of 300 random pentagons exactly. The other 6 have an angle $\le36°$.

**Lower-bound certificate (Proposition 5).**
* The pentagon $P^\ast$ is the best B&B shape `opt2s2` scaled by 20 and rounded to integers, with $\gamma\approx31.58°$.
* B&B at 30° gave 1,992 candidate witnesses. A cutting-plane loop picked 140 of them (add the candidate most violated by the current window cover; stop when no cover exists). Greedy removal brought this to 84, rounded to denominators $\le1000$.
* Random subsets of up to 640 of the 1,992 candidates were all coverable, so the obstruction needs well-chosen points. I found no small certificate. A Lean version would need a reflective search checker and was not attempted.

## 3. Approaches tried for a proof, and where each stopped

* **Corner and edge counting.** Each vertex with $\beta_j>36°$ must lie in another light's wedge. Each vertex sees the other four at gaps of average exactly 36°: 15 gaps with total $3\pi$. This only shows that the problem is tight on average.
* **Middle-sector scheme** ($p=V$). Exact cover (Corollary 3), but the apertures are the tip angles. It works only when all tips equal 36°.
* **Pinwheel through one point** (each wedge has a common point on a boundary ray). It is optimal for the regular pentagon, where it is a sliding pentagram with sliders at edge midpoints. No general existence argument was found.
* **Sliding pentagram** (Theorem 2): proved and formalised, and it reduces the problem to Conjecture S.
  * The equal-aperture family: each slider moves angle between the two neighbouring lights on the 5-cycle of lights, but the transfer is not conservative. At a mixed configuration no conservation identity holds.
  * The greedy chain works numerically with a margin except near equal-tip pentagons, where it is tight.
  * A full proof needs an exact inequality, tight on that two-parameter family. I did not find one.
* **Computer-assisted proof over shape space.** Not attempted. Shape space has six dimensions, and the slider bound is tight on a two-dimensional family, so interval methods would fail there. The true $\gamma\le31.8°$ leaves about 4° of margin. A cell decomposition using direct aimings rather than sliders might be feasible but large.
