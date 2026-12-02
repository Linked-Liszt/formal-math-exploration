# Five floodlights of 36° on a convex pentagon: what is proved

This attempt was made by claude-opus-5-5 at xhigh effort, on 2026-11-29.

**Status.** The question is not resolved here. This file proves a covering theorem (§2), also proved in Lean. That theorem reduces the question to a finite-dimensional inequality (§3), which I could not prove in general (§4). The file also gives a computer-assisted lower bound (§5) and exact certificates for specific pentagons (§6). Paper statements are marked **[paper]**, statements proved in Lean **[Lean]**, and exact computations **[computer]**.

## 0. The question and conventions

$P$ is a strictly convex pentagon with vertices $V_0,\dots,V_4$ in counterclockwise order. Indices are taken mod 5. Write $\operatorname{cross}(a,b)=a_xb_y-a_yb_x$. A *floodlight* of aperture $\alpha<\pi$ at $V$ is a closed wedge (cone) with apex $V$ and opening angle $\alpha$, aimed in any direction. The question is whether, for every such $P$, five floodlights of aperture $\pi/5$, one at each vertex, can be aimed so that their union contains $P$.

Two routine reductions **[paper]**:

* **Closed vs. open.** The union of finitely many closed wedges is closed, and $P$ is the closure of its interior. So covering the interior is the same as covering $P$.
* **Small angles and aiming direction.** If some interior angle $\beta_i\le\pi/5$, the floodlight at $V_i$ covers $P$ alone. Otherwise each wedge may be rotated to lie inside the interior angle at its vertex. Rotating a wedge that sticks out of the angle $C_i$ until it lies inside $C_i$ gives a superset of $W\cap C_i\supseteq W\cap P$.

## 1. The pentagram identity [paper; exact check]

Let $t_i=\angle V_{i+2}V_iV_{i+3}$, the angle at $V_i$ subtended by the opposite edge. These are the tip angles of the pentagram formed by the diagonals.

**Lemma 1.** $t_0+t_1+t_2+t_3+t_4=\pi$.

*Proof.* The diagonals $V_{j-1}V_{j+1}$ and $V_jV_{j+2}$ meet at $X_j$, and $K=X_0\cdots X_4$ is a convex pentagon with interior angles $\kappa_j$, $\sum\kappa_j=3\pi$. The tip at $V_i$ is the triangle $V_iX_iX_{i-1}$. Its base $X_{i-1}X_i$ lies on the diagonal $V_{i-1}V_{i+1}$, a side line of $K$. Its base angles are therefore the supplements $\pi-\kappa_i$ and $\pi-\kappa_{i-1}$. Hence $t_i=\kappa_i+\kappa_{i-1}-\pi$. Summing gives $\sum t_i=2\cdot 3\pi-5\pi=\pi$. ∎

`verify.py` [1] checks the identity exactly on 300 random rational pentagons. The product of the five Gaussian rationals $\overline{(V_{i+2}-V_i)}(V_{i+3}-V_i)$ is a negative real, so the sum is $\pi$ mod $2\pi$. Floating point then excludes $3\pi$.

So the total aperture $5\cdot\pi/5=\pi$ equals the total tip angle. That is why $\pi/5$ is a natural threshold for pentagons.

## 2. The sliding-pentagram covering theorem [paper; Lean `sliding_cover`]

For each $j$, choose a point $p_j$ on one of the two edges at $V_j$:

* $p_j$ is **behind** if $p_j\in[V_j,V_{j-1}]$;
* $p_j$ is **ahead** if $p_j\in[V_j,V_{j+1}]$;
* $p_j=V_j$ is both.

Let $W_i=\{x:\operatorname{cross}(p_{i+2}-V_i,x-V_i)\ge0,\ \operatorname{cross}(x-V_i,p_{i+3}-V_i)\ge0\}$. This is the closed wedge at $V_i$ between the rays towards $p_{i+2}$ and $p_{i+3}$. Both points lie on the boundary path $V_{i+1}V_{i+2}V_{i+3}V_{i+4}$, inside the interior angle at $V_i$. So the wedge's aperture is the angle $\angle p_{i+2}V_ip_{i+3}<\pi$.

**Theorem 2.** If at least one $p_j$ is behind and at least one $p_k$ is ahead, then $P\subseteq W_0\cup\cdots\cup W_4$.

*Proof.* Take $x\in P$ outside every $W_i$. For each $i$ one of two strict inequalities holds:
$$A_i:\ \operatorname{cross}(p_{i+2}-V_i,\,x-V_i)<0\qquad\text{or}\qquad B_i:\ \operatorname{cross}(p_{i+3}-V_i,\,x-V_i)>0 .$$
$A_i$ says $x$ is strictly right of the chord $V_i\to p_{i+2}$. $B_i$ says $x$ is strictly left of the chord $V_i\to p_{i+3}$. We use one standard fact about a convex polygon (**C**). For boundary points $u\ne w$, the boundary arc from $u$ counterclockwise to $w$ lies in the closed right half-plane of $u\to w$. The other arc lies in the closed left half-plane. Consequently $P\cap\{\text{strictly right of }u\to w\}$ is contained in the convex hull of the arc $u\to w$.

*Fact 1: $B_i$ and $A_{i+1}$ are incompatible.*
* Let $q=p_{i+3}$. Points of $P$ satisfying $B_i$ lie in the hull of the arc from $q$ to $V_i$.
* $q$ lies on the path $V_{i+2}V_{i+3}V_{i+4}$, so that arc is part of the arc from $q$ to $V_{i+1}$.
* By (C), the arc from $q$ to $V_{i+1}$ lies weakly left of $V_{i+1}\to q$. $A_{i+1}$ requires $x$ strictly right of that chord.

*Fact 2: if $p_j$ is behind, $A_{j-2}$ and $A_j$ are incompatible.*
* Points satisfying $A_{j-2}$ lie in the hull of the arc from $V_{j-2}$ to $p_j$. Since $p_j$ is behind, that hull is the triangle $V_{j-2}V_{j-1}p_j$.
* That arc lies inside the arc from $p_{j+2}$ to $V_j$, because $p_{j+2}$ precedes $V_{j+3}=V_{j-2}$.
* By (C), the arc from $p_{j+2}$ to $V_j$ lies weakly left of $V_j\to p_{j+2}$. $A_j$ requires $x$ strictly right of that chord.

*Fact 3: if $p_k$ is ahead, $B_k$ and $B_{k+2}$ are incompatible.*
* $B_{k+2}$ concerns the chord $V_{k+2}\to p_{k+5}=p_k$. Its points lie in the hull of the arc from $p_k$ to $V_{k+2}$. Since $p_k$ is ahead, that hull is the triangle $p_kV_{k+1}V_{k+2}$.
* That arc lies inside the arc from $V_k$ to $p_{k+3}$, which by (C) lies weakly right of $p_{k+3}\to V_k$.
* That is exactly the closed complement of $B_k$.

*Conclusion.* Suppose $B_i$ holds for some $i$. Then $A_{i+1}$ fails by Fact 1, so $B_{i+1}$ holds. Going round the cycle, all $B_i$ hold, which contradicts Fact 3 at an ahead index $k$. Otherwise no $B_i$ holds, so all $A_i$ hold, which contradicts Fact 2 at a behind index $j$. ∎

**Lean.** `Check.lean` proves Theorem 2 as `sliding_cover`, without the cap fact (C). Each Fact is a two-line algebraic certificate:
* Fact 1 uses the identity $\operatorname{cross}(A,B)\operatorname{cross}(e,X)=\operatorname{cross}(X,B)\operatorname{cross}(e,A)+\operatorname{cross}(A,X)\operatorname{cross}(e,B)$, with origin $q$ and $e$ the direction of the edge through $q$.
* Facts 2 and 3 use the barycentric identity for the triangles above.

The hypothesis is stated for an arbitrary strictly convex pentagon. Strict convexity means every triple $V_i,V_j,V_k$ in cyclic order has positive orientation. Sliders are given as points of mathlib `segment`s. `pstar_convex` shows the hypotheses are satisfiable.

**Corollary 3 (opposite triangles).** Take $p=V$. Then the five triangles $V_iV_{i+2}V_{i+3}$ cover every convex pentagon (Lean: `opposite_triangles_cover`). With Lemma 1, every convex pentagon can be illuminated by five vertex floodlights whose apertures are the tip angles $t_i$, which sum to $\pi$.

**The mixed hypothesis is needed.** `verify.py` [2] exhibits a pentagon with all five sliders far ahead whose wedges leave a hole. Conversely, the hypothesis is not necessary for coverage. The best aiming for the regular pentagon is the sliding configuration with every $p_j$ at the midpoint of edge $V_jV_{j+1}$, so every slider is ahead. It covers with apertures $\approx31.6°$. Its centre lies on all five chords $V_ip_{i+2}$, which is the borderline case of the all-$A$ pattern.

## 3. The reduction [paper]

**Corollary 4.** Suppose sliders as in Theorem 2 can be chosen, with at least one behind and one ahead, so that $\angle p_{i+2}V_ip_{i+3}\le\pi/5$ for every $i$. Then $P$ is illuminated by five vertex floodlights of aperture $\pi/5$.

*Proof.* A wedge between two rays at angle $\le\pi/5$ lies inside a floodlight of aperture $\pi/5$ with the same apex. Apply Theorem 2. ∎

This step, from a wedge with small angle to a floodlight, is elementary but **not** in Lean. `Check.lean` defines the floodlight `light V θ α` and the target predicate `Illuminable`. It proves the soundness lemma used in §5, but not this containment.

With $p=V$ the apertures are the tip angles, which sum to $\pi$ (Lemma 1). The slider configuration $p=V$ therefore works exactly when all tips equal $\pi/5$, as in the regular pentagon. Otherwise some tips exceed $\pi/5$, and the sliders have to move.

## 4. What remains open: the slider inequality [computer evidence only]

**Conjecture S.** Every convex pentagon with all interior angles $>\pi/5$ admits sliders with at least one behind, at least one ahead, and every $\angle p_{i+2}V_ip_{i+3}\le\pi/5$.

By Corollary 4, Conjecture S implies a positive answer for pentagons. Evidence (double precision; details in NOTES.md):

* **Random shapes.** Minimising the largest slider aperture over 200 random pentagons gave at most 34.4°.
* **Adversarial search.** Hill-climbing over pentagon shapes to *maximise* that minimum (4 runs) reached 35.67–35.95°, never past 36°. The maximisers have all five sliders at or next to the vertices and all tips close to 36°.
  * The bound in Conjecture S therefore appears **tight**, with equality at "equal-tip" pentagons such as the regular one. There $p=V$ gives exactly $\pi/5$.
  * For the regular pentagon the slider optimiser returns exactly 36° at $p=V$. Numerically, no mixed configuration does better.
* **Greedy chain.** Fix $p_{j_0}=V_{j_0}$, then set four apertures to exactly $36°$ one after another around the cycle. The last aperture came out $\le36°$ for some $j_0$ in all 2,818 random pentagons tried (best $j_0$: at most 29.1°). Over 16 adversarial runs the maximum over pentagons of the best-$j_0$ final aperture also approached 36° from below: 35.98° at most.

A proof of Conjecture S needs an exact inequality that is tight on a two-parameter family. I found no monotonicity to exploit. The transfer between the two lights that share a slider has no fixed sign (100,000 random trials). This is where the attempt stops.

## 5. A lower bound: some pentagon needs more than 30° [computer, exact; soundness lemma in Lean]

**Proposition 5.** The pentagon $P^\ast=(16,-6),(9,5),(-2,1),(-1,-8),(5,-13)$ (angles 90°, 102.5°, 103.6°, 136.2°, 107.7°) cannot be illuminated by five vertex floodlights of aperture $\pi/6$.

*Proof (computer-assisted).*
1. **Soundness.** If two points lie in one closed floodlight of aperture $\alpha\le\pi$ at $V$, they subtend an angle at most $\alpha$ at $V$ (Lean `dot_ge_of_mem`; the polar angles differ by at most $\alpha$ and $\cos$ is decreasing on $[0,\pi]$).
2. **Witness points.** `verify.py` lists 84 rational points strictly inside $P^\ast$.
3. **Compatibility.** For each vertex it decides exactly which pairs subtend more than $\pi/6$: $u\cdot w\le0$ or $4(u\cdot w)^2<3|u|^2|w|^2$.
4. **Windows.** The witness points lie in the interior angle at $V_i$, which is $<\pi$, so they are totally ordered by direction. A set of pairwise compatible points is then contained in a window: the run starting at its first point and extending while the angle to that point is $\le\pi/6$.
5. **Exhaustive search.** A search over one maximal window per vertex (235,338 nodes) finds no five windows covering all 84 points. So no aiming covers even the witness points.
6. **Controls.** The same search finds covers with aperture $\pi/5$, and for each half of the witness set. ∎

Numerically, the least aperture for $P^\ast$ is ≈31.58°. The largest value found over all pentagons is ≈31.81°; the regular pentagon needs ≈31.6°. So if Conjecture S (or the problem itself) holds, $\pi/5$ is not far from the true constant for pentagons. The constant lies between 30° (rigorous, Proposition 5) and 36° (conjectured), with ≈31.8° the numerical estimate.

## 6. Certified examples [computer, exact]

`verify.py` [3a] certifies, in exact arithmetic, illumination by five floodlights of aperture $\le\pi/5$ for:
* the nine hardest pentagons found by the numerical search (each needs ≈31.6–31.8°);
* via sliding-pentagram certificates, 294 further random rational pentagons ([3b]). Six more of the 300 sampled have an interior angle $\le36°$, so one floodlight suffices.

Rational direction vectors are used throughout. "Aperture $\le\pi/5$" is decided with $\cos^2(\pi/5)=(3+\sqrt5)/8$. Coverage is decided by exact clipping of the 32 half-plane systems that make up the uncovered set. These are examples, not a proof for all pentagons.
