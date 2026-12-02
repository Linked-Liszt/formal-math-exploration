# Exact witnesses for the radial pair statistics of periodic crystals

## Counting convention and finite criterion

Let the full-rank Euclidean lattice be $L$, and let $M=(p_1,\ldots,p_k)$ have distinct classes modulo $L$. Put $P=L+M$. At squared radius $t$ the per-particle coordination number, including the center once at zero, is

$$
 N_P(t)=\frac1k\sum_{i,j}\#\{d\in p_j-p_i+L:\ |d|^2=t\}.
$$

Indeed, from site $p_i$ the target site is uniquely $p_j+\ell$, with displacement $d=p_j+\ell-p_i$. Integer coordinates in a lattice basis are bounded on a bounded ball, so each summand is finite. Omitting the center changes both answers equally. All comparisons below have equal density as well as equal shell counts, so radial normalization to the ideal equal-scatterer PDF preserves equality.

Keep one **labelled copy** of each difference coset per ordered pair. One may split any such copy into its residues modulo a finite-index sublattice. If the resulting lists on both sides can be paired bijectively and an orthogonal linear map takes each paired coset onto its mate, the shell counts agree at every radius (for equal motif sizes). Restriction of each map to a sphere is a bijection. Summing over the labels counts every occurrence, including repeated cosets. The map may depend on the label. A match of unordered lengths or of supports alone gives no such conclusion. This is a sufficient test.

## A primitive three-site square pair, including published Figure 4(c)

Use $L=\mathbb Z^2$, $0<b<1/4$, and the following representatives modulo $L$.

| Site | A | B |
|---|---|---|
| 0 | $(0,0)$ | $(0,0)$ |
| 1 | $(0,2b)$ | $(0,-2b)$ |
| 2 | $(b,1/2+b)$ | $(1/2+b,-b)$ |

The edge $0\to1$ matches under negation. On $0\to2$ use $(x,y)\mapsto(y,-x)$. On $1\to2$ use $(x,y)\mapsto(-y,x)$, since $-(1/2-b)\equiv1/2+b\pmod1$. These maps preserve the square lattice. Linearity covers all reverse edges and identity covers the three loops. Even the three individual centered shell counts agree for corresponding site labels.

In either motif the vertical column at zero contains two classes and the other occupied column contains one. Every translation preserving the periodic set acts on its classes on the square torus. It must preserve the double column, hence has horizontal coordinate zero modulo one. It then preserves the singleton in the other column, forcing the vertical coordinate zero modulo one. Thus both full period lattices equal $L$. An isometry carrying one pattern onto the other would carry full period lattices onto each other by its linear part. The shortest vectors of $L$ are the signed coordinate vectors, so that part is a signed permutation. The three horizontal rows are distinct in each motif. The vertical direction is therefore the only coordinate direction with a repeated column and must be preserved. Measured from the double column, the singleton column's horizontal displacement would satisfy $1/2+b\equiv\pm b\pmod1$, impossible in the stated interval.

The choice $b=1/[2(1+\sqrt3)]$ gives the published table exactly, allowing integer translations of representatives. Taking $b=1/8$ and scaling by eight gives the integer square cell $8\mathbb Z^2$ and motifs $(0,0),(0,2),(1,5)$ and $(0,0),(0,-2),(5,-1)$. A local certificate for this specialization is the triangle with squared sides $4,10,10$ at $(0,0),(0,-2),(-3,-1)$ in B. In A a length-two edge has to be vertical since the only horizontal residues are 0 and 1 modulo eight. Its endpoints have a common horizontal coordinate. Any third lattice-grid vertex at squared distance ten from both lies one vertical unit from each and three horizontal units from them. Horizontal residues forbid that. This is the invariant used by Lean.

## The other three published planar examples

Coordinates below follow Appendix B, Table III, up to one common scale per pair. Each claim here has a paper certificate.

**Figure 4(a), hexagonal.** Take triangular coordinates in unit vectors meeting at 60 degrees, with period cell $3\mathbb Z^2$ in those coordinates. The motifs are $0,(0,1),(0,2)$ and $0,(0,1),(2,1)$. In the first every off-diagonal difference is congruent to a signed unit vector along the second axis. For the second, replace $(2,1)$ by $(-1,1)$ to obtain a unit equilateral triangle. The six directed edges likewise have representatives of length one. All six triangular-lattice unit vectors are related by 60-degree rotations preserving the period cell. Pair the six directed labels in any order, and match the three loops. The first pattern is itself a Bravais lattice, with a row period $(0,1)$ and three-point presentation. Its shortest bonds run along disjoint straight lines, so no unit equilateral triangle exists. The second has three primitive sites. A nonzero translation on three residue classes would cycle all three, making them a coset of an order-three subgroup, whereas $(0,1)$ and $(2,1)$ generate different lines modulo three. This example alone gives a mixed one-versus-three ambiguity.

**A counting identity for Figures 3(a) and 4(e).** Suppose $L\subset H$ with index four and take three of the four residue classes of $H/L$ as a motif on $L$. Each nonzero difference class has two ordered representations because exactly two of the four possible tails are forbidden, the missing tail itself and the tail leading to the missing head. The zero class has three. Thus the per-cell shell numerator is $2\Theta_H+\Theta_L$, where $\Theta_K(t)$ denotes the ordinary shell count. The additive group generated by site differences equals $H$, and every period is a site difference. Since the missing singleton modulo $L$ has trivial translation stabilizer in $H/L$, the full period lattice is $L$. An isometry must also carry the group generated by differences onto its counterpart.

**Figure 3(a), oblique.** Write $(x,y)$ for the Cartesian point $(x,\sqrt{55}y)$. Take the common lattice $L=\langle(16,0),(4,4)\rangle$. The table's squared length ratio is $7/2$ and its projection parameter is $1/4$. The first motif is $0,(13,1),(7,3)$, the second $0,(14,2),(8,0)$. Their difference groups have bases
$$
 H_A=\langle(-3,1),(13,1)\rangle,\qquad H_B=\langle(8,0),(2,-2)\rangle .
$$
For example, adjoining $(13,1)$ to $L$ adds its negative $(7,3)$ modulo $L$, and $(-3,1)=(13,1)-(16,0)$. For B, $(2,-2)=(16,0)-(14,2)$. Both displayed groups contain $L$ and have determinant of absolute value 16 in these coordinates, against 64 for $L$. Their basis Gram matrices both have diagonal $64,224$ and off-diagonal 16. They are isometric by matching the displayed bases, so the counting identity applies. Conversely the unique shortest period direction of $L$ is horizontal, since every nonhorizontal period has vertical component of magnitude at least $4\sqrt{55}>16$. Independent coordinate signs preserve $L$ only when the signs agree, since reflecting just one coordinate of $(4,4)$ would require 8 to be a multiple of 16. Neither identity nor negation takes $H_A$ to $H_B$, whose second coordinates are even. The patterns are incongruent.

**Figure 4(e), rectangular.** Now $(x,y)$ stands for $(x,\sqrt3 y)$. Use $L=4\mathbb Z^2$ in these coordinates. The motifs are $0,(1,1),(3,3)$ and $0,(0,2),(2,2)$. The two difference groups have respective bases $(1,1),(3,-1)$ and $(2,0),(0,2)$, both with Gram matrix $\operatorname{diag}(4,12)$. In each case the generators contain the motif and $L$ in their span and the index over $L$ is four by determinants. This proves equality as before. The quotient $H_A/L$ is cyclic of order four while $H_B/L$ has exponent two. No isometry can identify both the difference groups and the full period lattices. This uses the rectangular cell specified by the parameters $c_1=\sqrt3,c_2=0$.

## Two primitive sites in three dimensions

Use ordinary orthonormal Cartesian coordinates. Let $D=12\mathbb Z^3$, $g=(3,3,3)$, and $L=D+\mathbb Zg$. A primitive basis is $(12,0,0),(0,12,0),g$, since $4g-(12,0,0)-(0,12,0)=(0,0,12)$. The two structures are
$$
 P=L\cup(v+L),\qquad Q=L\cup(w+L),\qquad
 v=(1,2,8),\quad w=(1,4,7).
$$
For either shift $s$, neither $s$ nor $2s$ belongs to $L$ (first coordinates modulo three). A period outside $L$ would swap the two residue classes and force $2s\in L$. Thus each primitive cell has exactly two sites. Inversion $x\mapsto s-x$ exchanges the two site classes and makes counts about zero the per-site counts. The unshifted shells of $L$ agree term by term.

Split each shifted lattice into four cosets modulo $D$, with index $k=0,1,2,3$. The following are centered representatives in **Cartesian coordinates**. The last column is indexed by $k-1\pmod4$.

| $k$ | $v+kg$ mod $D$ | $w+(k-1)g$ mod $D$ |
|---|---|---|
| 0 | $(1,2,-4)$ | $(-2,1,4)$ |
| 1 | $(4,5,-1)$ | $(1,4,-5)$ |
| 2 | $(-5,-4,2)$ | $(4,-5,-2)$ |
| 3 | $(-2,-1,5)$ | $(-5,-2,1)$ |

On even rows use $(x,y,z)\mapsto(-y,x,-z)$, on odd rows $(x,y,z)\mapsto(-z,x,-y)$. Each map preserves $D$ and the norm and maps the whole labelled coset bijectively. This proves equality for all radii and keeps all multiplicities.

**Non-congruence.** The only shortest periods are $\pm g$. The nonzero elements of $D$ have length at least 12, the residue $2g+D$ has all coordinates of absolute value at least six, and the unique shortest representatives of $\pm g+D$ are $\pm g$. The table shows that from zero each pattern has a unique shortest bond, at squared length 21. Each row minimizes length coordinate by coordinate, with no ties. The other row minima are 42, 45, 30. Across the full pattern the shortest bond vectors are thus the indicated vectors and their negatives. Their absolute scalar product with $g$ is **3** for P and **9** for Q. Any Euclidean isometry carries the period lattice and the shortest bond directions to their counterparts and preserves this absolute product.

Equivalently, $0,g,(-2,1,4)$ in Q form a triangle with squared sides $27,21,30$. In P a bond of squared length 27 must be $\pm g$. The only shifted cosets that could contribute at 27 have minimum 21, and changing any coordinate of the minimizing representative by 12 increases its squared norm by at least $144-24\cdot4=48$. A pair of incident bonds of squared lengths 21 and 27 therefore has opposite side squared $21+27\pm6\in\{42,54\}$. Lean uses this triangle obstruction and checks the small possibilities in an eleven-by-eleven-by-eleven box by kernel reduction.

## Minimality and experimental meaning

A one-site presentation is a Bravais lattice. Real Euclidean Bravais lattices are spectrally rigid through dimension three by the low-dimensional lattice theorem. The project's two-site planar result covers arbitrary real cells in a genuine-versus-genuine comparison and a genuine-versus-Bravais comparison. Any nongenuine two-site presentation of distinct classes is a Bravais lattice. These exhaust all smaller cases, so the common minimum motif sizes are **three in two dimensions** and **two in three dimensions**, including when both examples are required to use primitive cells. The upper bounds and the spatial triangle obstruction are constructive. The lower bounds are invoked separately. [Planar lower bound](../two-site-pdf/README.md) · [Nilsson–Rowlett–Rydell, real lattice formulation](https://arxiv.org/abs/2110.09457).

Each pair is an ambiguity of the ideal radial two-point measurement at arbitrarily long range. The specified triangles give a local three-point measurement that distinguishes the structures. The result concerns equal scatterers at the specified sites with density and distance scale fixed.
