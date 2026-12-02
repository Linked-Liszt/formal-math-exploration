# Real-rooted families of skew Schur numerators

Throughout, rows increase weakly, columns strictly, and the alphabet is fixed under horizontal dilation. We use the actual degree of the tableau counting polynomial in the denominator convention. The arguments below apply only to feasible shapes.

## A short proof for two rows and three letters

Delete empty rows and columns. Let the top and bottom rows have lengths \(a,b\), with \(c\) common columns. First assume \(c\ge1\) and both overhangs \(a-c,b-c\) are positive. The endpoints of the two row intervals, in the convention that a row occupies \((\mu_i,\lambda_i]\), can be chosen as \((b-c,a+b-c]\) and \((0,b]\). The two-by-two Jacobi–Trudi formula gives
\[
4f(n)=(an+1)(an+2)(bn+1)(bn+2)
-((a+b-c)n+3)((a+b-c)n+2)(cn+1)cn .
\]
This also gives the right answer at zero. Its quartic coefficient is positive because \(ab-c(a+b-c)=(a-c)(b-c)>0\). Thus \(H=(1-t)^5\sum_{n\ge0} f(n)t^n\) has degree at most four, and \(H_i=\sum_{j=0}^i(-1)^j\binom5j f(i-j)\) for \(0\le i\le4\).

Set \(x=a-c-1,\ y=b-c-1,\ z=c-1\). These three variables are nonnegative. Substitute the displayed formula into \(H\), collect monomials in \(x,y,z\), and evaluate at the following rational points. For \(t=u/v\) in lowest terms with \(v>0\), the table is for \(4v^4H(u/v)\).

| Point | Constant term | Least and greatest nonzero monomial coefficients |
|---|---:|---:|
| \(-8\) | −1020 | −33840, −840 |
| \(-1\) | 16 | 8, 88 |
| \(-1/10\) | −15320 | −47720, −9 |
| \(0\) | 4 | 4, 4 |

Consequently there is a root in each of \((-8,-1),(-1,-1/10),(-1/10,0)\). Dividing by the three corresponding real linear factors leaves a polynomial of degree at most one. This proves real-rootedness even when the fourth-degree term vanishes. [Check.lean](Check.lean) proves that the explicit polynomial \(4H\) splits over the reals for *every* real \(x,y,z\ge0\). The reduction from tableaux to this polynomial uses the displayed Jacobi–Trudi identity on paper.

If an overhang vanishes, the shape is straight or becomes straight after rotation by 180 degrees. Rotation combined with reversing the alphabet is a tableau bijection compatible with every dilation. A single nonempty row is straight. The zero-overlap case follows from the product argument below. These cases complete the two-row, three-letter statement. The straight case is attributed to Brenti by the posing source. [SymCat's straight-shape discussion](https://www.symmetricfunctions.com/realRootedTableaux.htm#schurEhrhartRealRooted)

## A finite symbolic proof for unbounded row lengths

The theorem ranges and the numbers of certificates for them are in [NOTES.md](NOTES.md). The following describes exactly what the `--only proof` verifier proves.

1. For a connected diagram with \(r\) nonempty rows, replace the distinct integers among all \(\lambda_i,\mu_i\) by their ranks, starting at zero. Translating the entire diagram has no effect. The two rank lists are weakly decreasing, every rank occurs, each row has positive length, and adjacent rows overlap. Conversely every such rank pattern, with an arbitrary positive integer gap between each consecutive pair of ranks, specifies a connected skew diagram. Feasibility depends only on column heights, hence only on the rank pattern.
2. Write each gap as \(1+g_j\). Work over \(\mathbb Z[\mathbf g]\). Construct a polynomial in \(n\) that equals \(((k-1)!)^r f(n)\). For the \(ij\)-entry put \(m=n(\lambda_i-\mu_j)+j-i\). For positive slope use \(\prod_{h=1}^{k-1}(m+h)\), and for negative slope use zero. At zero slope use the same product if \(j\ge i\), and zero otherwise. This matrix agrees with scaled Jacobi–Trudi for all sufficiently large integers \(n\) at every allowed specialization. Some individual entries can differ at small \(n\). The **determinant** agrees at every \(n\), since both functions are polynomials and agree eventually. Polynomiality here follows independently from the integral marked order polytope in [NOTES.md](NOTES.md).
3. The determinant has degree at most \(B=r(k-1)\) in \(n\). Evaluate at \(0,\ldots,B\) and determine its degree \(d\) by forward differences over the polynomial ring. Form the coefficients of the scaled numerator \(P(t)\) by signed binomial convolution. If the degree of the count drops to \(d'\) at a specialization, \(P\) there is the desired scaled numerator times \((1-t)^{d-d'}\). Splitting of the product implies splitting of the desired numerator.
4. Each parameter box specifies either one positive integer gap or a lower bound on that gap. Substitute the fixed values, and shift the remaining gaps by their lower bounds so the new variables are nonnegative. Let \(D=\deg_t P\) after substitution. Degrees zero and one are immediate. Otherwise find \(D\) increasing rational points where the signs of \(P\) alternate *throughout the box*. For each proposed point \(t=u/v\) check all monomial coefficients of \(v^DP(u/v)\) in the shifted variables. A strictly signed constant and all other coefficients weakly of the same sign certify the strict sign everywhere. The intermediate value theorem gives \(D-1\) distinct real roots at every specialization. A real polynomial of degree at most \(D\) with that many distinct real roots splits.
5. When uniform signs are insufficient, split an unbounded integer gap \(g\ge b\) into \(g=b\) and \(g\ge b+1\). Both children must pass. The verifier starts with all gaps at least one, exhausts the stack, and raises an error on any unresolved box. Finding sign points is heuristic. Checking the points and the covering partition is exact. No extrapolation in the row lengths is involved.

## Products, disconnected shapes, and small alphabets

If the components of a skew shape share neither rows nor columns, choices of tableaux in the components are independent, including after dilation. Edge-connected components of skew diagrams have this property because every row and column is an interval. Thus the count sequence is a pointwise product. A polynomial count sequence with positive constant and real-rooted Ehrhart numerator is a Pólya frequency sequence by the generating-function characterization (Ehrhart numerator coefficients are nonnegative). Wagner's theorem preserves this property under pointwise products of polynomial sequences. The same characterization then gives a real-rooted numerator for the product. This extends every connected family proved here to arbitrary disjoint unions of its members with the same alphabet. It also proves the conjecture for any disjoint union of translated straight shapes at every feasible alphabet size. [Wagner, *Total positivity of Hadamard products*](https://doi.org/10.1016/0022-247X(92)90261-B)

For \(k=1\) feasibility forces a horizontal strip and the count is one. For \(k=2\), columns of height two are forced to contain 1 above 2. In each row the forced 1s occupy a prefix (overlap with the row below), and the forced 2s occupy a suffix (overlap with the row above). These intervals are disjoint by feasibility. The remaining middle run, of length \(w_i\), can be filled independently with some 1s followed by 2s. After dilation it contributes \(nw_i+1\) choices. Each factor is the counting polynomial of a single row on two letters, hence the product argument proves the claim for **all** feasible shapes when \(k=2\).

## A connected family with unbounded alphabet and number of rows

Suppose \(k\ge2\) and every nonempty column has height \(k-1\) or \(k\). Group consecutive columns with the same top and bottom into rectangular blocks. Across a boundary, let the left column have height \(h\) and let the top of the right column be \(s\ge0\) rows higher. At any common row of rank \(i\) from the top on the left, the left entry is at most \(i+k-h\), while the right entry is at least \(i+s\). The row comparison is therefore automatic for \(h=k\), or for \(h=k-1\) and \(s\ge1\). The only remaining possibility would have \(h=k-1,s=0\). A taller right column would extend below the bottom of the left one, impossible in a skew partition shape. An equally tall right column belongs to the same block. Thus every block boundary imposes no further choices, and the same proof applies after dilation.

Full-height blocks are forced. In a height-\(k-1\) block every column omits one letter. Row inequalities say precisely that the omitted letters form a weakly decreasing sequence. A block of original width \(w\) therefore contributes \(\binom{nw+k-1}{k-1}\), the count of a single row of length \(nw\) on \(k\) letters. Wagner's product argument proves real-rootedness for the whole shape. For example, columns of height \(k-1\) whose tops move up one row at successive block boundaries give connected skew shapes for every \(k\ge3\), with arbitrarily many blocks of arbitrary widths. This proof is on paper.
