# Seven lattice directions — proof candidate and search record

**Claim for coordinator review.** The minimum is 10. The argument below excludes both 8 and 9 with unrestricted integer coordinates and directions. It uses the known nonexistence of a seven-direction lattice U-polygon, plane Bézout, and elementary moment and parity arguments. The computational search is independent of the lower-bound proof.

## 1. What the sources establish

Literature checked 2026-11-25 (project date). Alpers–Larman minimize over different finite point sets and pairwise independent directions spanning the ambient space. Alpers–Gritzmann Problem 1 takes distinct one-dimensional lattice subspaces and binary lattice sets. In the plane, spanning is automatic here. Common points cancel, so a minimizing pair is disjoint. Even if arbitrary real directions are allowed for lattice sites, a line through an unmatched site must contain an opposite-colour lattice site, hence has rational direction. A primitive vector up to sign represents each such direction. Theorem 2.2 gives the lower bound 8, and Fig. 12(b) of the survey gives 10. [Alpers–Larman, §2](https://arxiv.org/html/1406.0781v3#S2) · [Alpers–Gritzmann, Problem 1 and Fig. 12](https://arxiv.org/html/1809.06141)

Write $S=F\cup G$. Its hull is two-dimensional since a nonempty disjoint ghost on a line cannot have a second direction. Each of the two support lines parallel to a measured direction meets both colours. Thus the hull has at least 14 edges and 14 vertices. With just 14 sites every site is a vertex. Every line through a vertex parallel to a measured direction would then contain a second vertex, making the hull a lattice U-polygon for seven directions. Gardner–Gritzmann rule this out. This is the proof idea of Theorem 2.2, together with the elementary bound of seven opposite-colour partners through each site. At 16 or 18 sites there can be additional hull directions, and some support sites can lie in edge interiors or in the hull interior. [Alpers–Larman, proof of Theorem 2.2](https://arxiv.org/html/1406.0781v3#S2) · [Gardner–Gritzmann, Theorem 4.5](https://doi.org/10.1090/S0002-9947-97-01741-8)

## 2. Signed moments of a hypothetical small pair

Suppose $n=8$ or $9$. Write $L(f)=\sum_F f-\sum_G f$ and introduce the homogeneous binary forms
$$
M_k(U,V)=L((Ux+Vy)^k).
$$
For each direction $v_i=(a_i,b_i)$, the line-count identity gives $M_k(-b_i,a_i)=0$. Thus the seven distinct linear forms $a_i U+b_i V$ divide $M_k$ jointly. It follows that $M_0,\ldots,M_6=0$, and
$$
 M_7=\lambda P,\qquad P=\prod_{i=1}^7(a_i U+b_i V).
$$
Comparing coefficients in characteristic zero, $L$ vanishes on all polynomials of degree at most six. In particular any real cubic (degree at most three) vanishing on $F$ vanishes on $G$, by applying this to its square. The degree-six moment observation also appears as a Prouhet–Tarry–Escott implication in [Alpers–Gritzmann, Theorem 25](https://arxiv.org/html/1809.06141#S8.SS2).

## 3. The case of a nonzero seventh moment

We may change both sets and the directions by an invertible rational linear map and clear denominators. Such a map preserves incidence and the matching on each occupied line. The following normalization actually uses integer maps of nonzero determinant on the sites, with primitive representatives reselected for the image directions.

**Balancing lemma.** Seven distinct primitive directions can be put in coordinates where precisely three have residue $(1,0)$ modulo 2. There are three possible nonzero residues. Let
$$
 E=\sum_{i<j}\nu_2(|\det(v_i,v_j)|).
$$
This is a finite nonnegative integer. If some class contains $k\ge4$ vectors, send that class to $(0,1)$ by a unimodular integer matrix (coordinate swap or shear suffices). Apply $(a,b)\mapsto(a,2b)$ and divide each resulting vector by its gcd. Exactly the $k$ vectors with even $a$ require division by 2. Every determinant gained one factor of 2, and each divided vector loses one factor in each of six determinants. Hence $E$ changes by $21-6k<0$. Iterate until each class has at most three vectors. Since seven vectors occupy three classes, one class has exactly three. Move it to $(1,0)$ by a final unimodular change. This proves termination without any coordinate bound.

In these coordinates let $p_j=[U^j V^{7-j}]P$ and $h_j=p_j/\binom7j$. All eight binomial coefficients are odd. Over $\mathbb F_2$, precisely three factors reduce to $U$; each remaining factor has $V$-coefficient one. Consequently $h_0,h_1,h_2$ reduce to zero and $h_3$ reduces to one. The rational matrix
$$
 H=(h_{i+j})_{0\le i,j\le3}
$$
is invertible: its entries have odd denominators, and reversing the columns modulo 2 gives a triangular matrix with diagonal ones.

There are ten monomials of degree at most three. Evaluation on $F$ therefore has a nonzero rational kernel polynomial $q$. By multiplication by a monomial if necessary choose $q$ of degree exactly three. It vanishes throughout $S$. Write its leading part as $\sum_{j=0}^3 c_j x^j y^{3-j}$. For $i=0,1,2,3$, use $L(qx^i y^{4-i})=0$. Lower terms have degree at most six. The remaining equation is
$$
 0=\sum_{j=0}^3 c_j L(x^{i+j}y^{7-i-j})
   =\lambda\sum_{j=0}^3 c_j h_{i+j}.
$$
If $\lambda\ne0$, invertibility gives $c=0$, contradicting the choice of degree. So $M_7=0$. This last conclusion is coordinate-independent. All signed moments through degree seven now vanish.

## 4. The zero seventh moment forces two cubics

Choose an exposed vertex $p$ of the hull, swapping colours so $p\in F$. There is an affine linear function $\ell$ zero at $p$ and strictly positive at all other sites (choose a supporting normal in the interior of its normal cone). If cubic evaluation onto $\mathbb R^F$ were surjective, some cubic $r$ would be one at $p$ and zero on the rest of $F$. Then
$$
 \sum_G\ell r^2=\sum_F\ell r^2=0.
$$
The degree is at most seven, and every summand on $G$ is nonnegative with $\ell>0$, so $r=0$ on $G$. But the degree-six identity says $\sum_G r^2=\sum_F r^2=1$. Therefore evaluation has rank at most $n-1\le8$. Its kernel contains two independent real polynomials $q_1,q_2$ of degree at most three, both vanishing on all of $S$ by the square identity. For $n=8$, the existence of two such polynomials already follows in §2 by dimension, independently of §3 or the seventh moments.

## 5. Two independent cubics cannot contain the support

Take the gcd $B$ of $q_1,q_2$ over the complex numbers, normalized to leading coefficient one in a fixed monomial order. Conjugation fixes the normalized gcd, so $B$ has real coefficients. Put $d=\deg B$. Independence gives $d\le2$. After division by $B$ the residual polynomials have no common component, so by plane Bézout there are at most $(3-d)^2$ distinct sites off $B=0$. For this bound homogenize each residual to its actual degree: the line at infinity cannot be a component of either homogenization. A nonzero constant residual contributes no intersection points.

- If $d=0$, there are at most nine sites, whereas $|S|\ge16$.
- If $d=1$, at most four sites lie off one line. At most two sites on a line are hull vertices, giving at most six vertices altogether.
- If $d=2$, at most one site lies off the conic. Since $L(B^2)=0$, one such site would contribute a single nonzero signed square. Thus every site lies on $B=0$. If this curve contains a real line, it is a union of at most two real lines and accounts for at most four hull vertices.

In the remaining case $B=0$ contains no real line. For any measured direction $v$, put $c=B_2(v)$, where $B_2$ is the homogeneous quadratic part. Each line $p+t v$ through a site $p$ contains a second site, and hence two distinct roots of $B(p+t v)$. Its quadratic coefficient $c$ must be nonzero, since a polynomial of degree at most one with two roots vanishes on the entire line. The second intersection is consequently
$$
 R_v(p)=p-\frac{\nabla B(p)\cdot v}{c}\,v .
$$
This is an affine map of the plane. It exchanges each site with its unique second site, hence permutes $S$. It is invertible, since its image contains $S$ which spans the plane affinely. It therefore permutes the vertices of the hull. Every hull vertex has a *different hull vertex* on its parallel line in every measured direction. The hull is a lattice U-polygon for seven directions, excluded by Gardner–Gritzmann's theorem cited in §1. This eliminates the last case.

There is also a short independent way to check the conic contradiction. The affine maps preserving the spanning set $S$ form a finite group (their permutations on $S$ determine them) and fix its centroid. Their linear parts are rational because three affinely independent rational sites and their images determine each map. In coordinates centered at the centroid, averaging the Euclidean inner product over the group makes it a subgroup of the orthogonal group of a plane. Its orientation-preserving subgroup is finite cyclic. A generating rotation has trace a rational algebraic integer, since its eigenvalues are roots of unity. Its trace is thus one of $-2,-1,0,1,2$, giving order $2,3,4,6,1$, respectively. There can be at most six orientation-reversing elements, since these form one coset. Yet each chord map reverses orientation: its linear part acts by minus one on $v$ and by the identity modulo the line spanned by $v$, as follows from the displayed formula. The seven maps are distinct because their minus-one eigendirections are distinct. This gives the same contradiction.

Combining §§2–5 with the published bounds gives the candidate equality $n(2,7)=10$. The positive square arguments require actual positive measures on each colour; the cardinality and disjoint-support steps here use the problem's binary sets. The parity argument requires rational directions. No coordinate enumeration enters the proof.

## 6. Independent finite search

The search ran before the proof was completed. In a square of $N$ sites per side, reduce the signed support polynomial modulo 2. The resulting binary mask has exactly $2n$ ones because the sites are distinct and disjoint. For each primitive direction $v$, even line sums imply divisibility by $X^v-1$ in the Laurent ring over $\mathbb F_2$: in coordinates with $v$ a coordinate vector this is evaluation at one in that variable. These binomials are prime (the quotient is a Laurent ring in one variable) and nonassociate across distinct directions.

Represent each direction by $a>0$, or $(0,1)$ if $a=0$. Shift its binomial to have minima zero in both exponent coordinates. The product has widths $s_x=\sum |a|,\ s_y=\sum |b|$, since extreme coefficients in each variable multiply in a domain. This holds for minima as well as maxima; hence every allowable quotient has coordinates in $[0,N-1-s_x]\times[0,N-1-s_y]$. Exhaust all seven-subsets satisfying $s_x,s_y<N$, identify square reflections and coordinate interchange, and enumerate all nonzero binary quotient arrays in Gray order. A support of weight 16 or 18 would then need balanced colouring; none occurred even at the binary-mask stage. This procedure includes every multiple and every lattice direction possible for the box.

| Sites per side | Direction sets meeting width tests | Square-symmetry representatives | Nonzero quotient masks across representatives | Weight 16 | Weight 18 | Wall time |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 6,216 | 1,571 | 1,420,349 | 0 | 0 | 0.159 s |
| 13 | 25,536 | 6,419 | 1,231,821,825 | 0 | 0 | 79.795 s |

Times are single-process wall times measured inside the search. Boxes are inclusive $[0,N-1]^2$ up to translation. Run `python3 results/seven-direction-ghost/search_box.py --side 13` to reproduce the larger row. There was no separate unrestricted search of torus lifts or polygon colourings.

## 7. Prior-resolution screen

- Read the source theorem, proof, definitions, problem and figure cited in §1. Ghiglione distinguishes the computed pure-product upper bounds from established optima; Table 3.4 gives $2n=20$ for seven. The size-10 binary witness has also been recounted directly in `verify.py`. A pure-product search alone gives no lower bound on general multiples. [Ghiglione, §§3.4–3.5, Tables 3.1 and 3.4](https://mediatum.ub.tum.de/doc/1453778/882647.pdf)
- Queried the OpenAlex forward-citation lists for both published works and inspected all 11 and 4 returned titles, respectively. The first includes the survey, thesis, boundary ghosts, grey-scale uniqueness and PTE/design papers. The second includes error correction and polyatomic tomography. No title identified a resolution of the unrestricted seven-direction binary minimum. Index coverage and title screening limit this conclusion. [Alpers–Larman forward citations](https://api.openalex.org/works?filter=cites:W2018464503) · [Alpers–Gritzmann forward citations](https://api.openalex.org/works?filter=cites:W2892138200)
- Searched for “smallest switching components” with seven directions, lower bounds, cubics, Alpers–Gritzmann, Ghiglione and Prouhet–Tarry–Escott, including an arXiv/Lean query. The 2007 paper connects planar moment solutions and tomography, the 2025 paper constructs degree-five ellipsoidal designs, and the 2026 paper studies PTE solutions via combinatorial designs. Matching moments alone does not certify seven matching projection histograms. [Alpers–Tijdeman](https://www.sciencedirect.com/science/article/pii/S0022314X06001661) · [Matsumura–Sawa](https://doi.org/10.1007/s11139-025-01247-8) · [Inagaki et al.](https://arxiv.org/abs/2603.11100)
- Case-insensitive keyword search of both local catalogue copies (`.scratch/sc/CONTENTS.md` and `.scratch/sc/README.md`) for `tomograph|switching component|Tarry|seven.direction|X.rays` returned no hits. The screen located no earlier proof of the equality. Priority and independent verification remain outstanding.

- Bianchi–Longinetti Proposition 3 treats sets with $m+h$ points under the hypothesis $m>4h^2+11h$. Neither $h=1$ nor $h=2$ meets that hypothesis for seven directions. [Original proposition](https://doi.org/10.1007/BF02187787)
