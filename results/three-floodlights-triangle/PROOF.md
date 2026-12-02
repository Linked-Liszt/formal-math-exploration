# Three prescribed vertex lights illuminate a triangle

**Theorem.** Let the three positive apertures have sum at least 120°. On any nondegenerate triangle they can be assigned one per vertex so that their closed wedges cover the closed triangle. At total 120° it suffices to try three cyclic assignments and to start each wedge along the next edge, opening toward the triangle.

Contreras, Czyzowicz, Fraiji and Urrutia state the arbitrary-aperture assertion as a conjecture in §2. Their preceding theorem concerns three equal 30° lights. [CCCG 1998](https://www.matem.unam.mx/~urrutia/online_papers/cccg98-contreras-illuminating.pdf)

## 1. Test for an assignment

Label the vertices in boundary order, with indices modulo three. Write $A_i$ for the interior angle at vertex $V_i$ and $b_i$ for the aperture assigned there. Inside the triangle, light $i$ covers the points whose direction from $V_i$ makes angle at most $b_i$ with the ray to $V_{i+1}$. The wedge includes its apex. Either orientation of the vertex ordering works.

If some $A_i\le b_i$, light $i$ alone covers the triangle. Otherwise all $0<b_i<A_i<\pi$. An assignment succeeds whenever
$$
\prod_i\sin(A_i-b_i)\ \le\ \prod_i\sin b_i. \tag{1}
$$

To see this, the boundary is covered because each side belongs to its starting wedge. For an interior point $x$, let $t_i$ be its angle from the outgoing edge at $V_i$. The remaining angle is $A_i-t_i$. Put $d_i=|x-V_i|$. Applying the sine rule to $V_i,V_{i+1},x$ gives
$$
d_i\sin t_i=d_{i+1}\sin(A_{i+1}-t_{i+1}).
$$
Multiplication cancels the three positive distances, giving $\prod_i\sin t_i=\prod_i\sin(A_i-t_i)$. If all lights missed $x$, then $t_i>b_i$ at each corner. On $(0,A)$ the function $t\mapsto\sin t/\sin(A-t)$ is strictly increasing, since
$$
\sin t\sin(A-b)-\sin b\sin(A-t)=\sin A\sin(t-b)>0
\quad(0<b<t<A<\pi).
$$
Thus the product of these ratios at the $t_i$ would strictly exceed its value at the $b_i$, which is at least one by (1). The sine rule gave exactly one, a contradiction. This proves the test, including equality in (1).

## 2. A successful assignment exists

First scale the apertures down proportionally to sum $2\pi/3$, and call the scaled apertures $a_j$. A covering by the smaller apertures can be enlarged at the same vertices. Put $m=\pi/3$.

Use the rows of the following table as assignments. Entry $r_{ki}$ gives the light assigned at vertex $i$ in trial $k$.

| Trial | $V_0$ | $V_1$ | $V_2$ |
|---|---:|---:|---:|
| 0 | 0 | 1 | 2 |
| 1 | 1 | 2 | 0 |
| 2 | 2 | 0 | 1 |

Every vertex sees every aperture once. Hence if any $A_i\le a_j$, one of the trials covers by a single light. Assume from now on that every $a_j$ is smaller than every $A_i$. In particular $0<a_j<m$, since the average triangle angle is $m$.

Set $L(t)=\log\sin t$ for $0<t<\pi$. This function is concave there, as sine is positive and concave and the logarithm is increasing and concave. For a fixed light $j$, apply Jensen's inequality to the three residual angles obtained by placing it at the three vertices. Their average is $m-a_j$, so
$$
\sum_i L(A_i-a_j)\le 3L(m-a_j).
$$
The aperture sum supplies the comparison with the next light. Namely $a_{j+2}<m$ and $a_j+a_{j+1}+a_{j+2}=2m$ imply $0<m-a_j<a_{j+1}<m$. On this interval sine and logarithm are increasing, so $L(m-a_j)\le L(a_{j+1})$.

Summing over lights and regrouping by the table gives
$$
\sum_k\sum_i L(A_i-a_{r_{ki}})
=\sum_j\sum_i L(A_i-a_j)
\le 3\sum_j L(a_j).
$$
Some row therefore has residual log-sine sum at most $\sum_j L(a_j)$. Each row uses each aperture once, so exponentiation is exactly (1) for that row. This proves the theorem. To choose an assignment in practice, take a full corner if available. Otherwise select the cyclic row with the smallest residual sine product.

**Boundary cases.** Equality of an aperture and a corner belongs to the full-corner case. An equilateral triangle with three 40° lights has slack. The familiar tight triple of 30° lights has total 90° and satisfies (1) at equality on the equilateral triangle. The proof above uses positive apertures throughout, however small. Near a flat triangle the smallest corner is eventually below the largest aperture, which is at least 40° at exact total.

## 3. Formal and finite certificates

In Check.lean, `TriangleLights.mainReduction` takes the existence of a three-by-three table of bijections in both directions as its sole named computational hypothesis. The finite witness is $r_{ki}=i+k\pmod 3$. Translation is a bijection, so Lean also proves this hypothesis as `TriangleLights.certificate`. Both programs replay the finite witness exactly. The external programs serve as independent checks of the table. The Lean kernel checks the geometric argument, both applications of Jensen, the table, and their composition.

`TriangleLights.three_lights_triangle` treats exact total and an explicitly edge-aligned closed wedge. `TriangleLights.prescribed_floodlights` proves the source's at-least version for all noncollinear triples in the complex plane. It sends each point to its Cartesian coordinates and uses the existing polar-coordinate floodlight definition from the pentagon proof. In particular the assignment and aims are chosen before the point to illuminate. The formal proof handles boundary points via the closed hull, expands the angular half-plane test into polar coordinates for both orientations, and enlarges the scaled lights back to their prescribed widths.

## 4. Why the worst-case total is sharp (paper only)

The source states that 120° is also a lower bound. Here is a compactness argument making the positive-aperture qualification explicit. Fix any total $0<S<120°$. On an equilateral triangle consider the splits $(\varepsilon,(S-\varepsilon)/2,(S-\varepsilon)/2)$ as $\varepsilon\downarrow0$. If covers existed for arbitrarily small positive $\varepsilon$, pass to a subsequence with fixed assignment and convergent aiming directions on the circle. The limiting wedges cover: for each fixed point, one of the finitely many lights covers it infinitely often, and containment in a closed wedge passes to the limit. One limiting wedge is a ray. The other two must already cover the whole triangle, since their union is closed and the triangle minus the ray is dense in the triangle.

Call the two remaining vertices $A,B$. Each aperture is $S/2<60°$. To cover the midpoint of $AB$, one of the two lights, say $A$, must contain the direction along the base to the other vertex. Then it misses $AC$ except at $A$, because its aperture is smaller than the angle at $A$. The closed wedge at $B$ must cover all of $AC$, which requires at least 60° there. This contradiction shows that some positive split of every smaller total fails. Only the sufficiency theorem in §§1–3 is formalized here.
