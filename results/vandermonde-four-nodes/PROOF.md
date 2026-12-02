# The unrestricted four-node minimum

Use columns for nodes, rows for powers starting at zero, and the induced infinity norm (maximum absolute row sum). All nodes are real and strictly ordered. The proof of the global comparison in §4 is computer-assisted. All decimal interval endpoints below denote rationals.

## 1. The exact objective and its scale

Write the cardinal polynomial at node $x_i$ as $L_i(z)=\prod_{j\ne i}(z-x_j)/\prod_{j\ne i}(x_i-x_j)$. Its coefficients in ascending degree order form row $i$ of the inverse, since evaluating them at every node gives row $i$ of the identity. At order four, if $u,v,w$ are the other nodes, the absolute row sum is
$$
 R_i=\frac{1+|u+v+w|+|uv+uw+vw|+|uvw|}{|(x_i-u)(x_i-v)(x_i-w)|}.
$$
In any order, the numerator is the sum of the absolute elementary symmetric functions of the other nodes, including degree zero. The triangle inequality bounds it by the product of $1+|x_j|$ over those nodes. The row bound is exact precisely when the nonzero remaining nodes have one sign (including the vacuous case). Sufficiency follows degree by degree. If both signs occur, the degree-one inequality is strict. Equality after taking a maximum requires at least one row attaining the maximum product bound to satisfy that sign condition. For $(-2,-1,1,2)$ the inverse norm is $5/3$ and the maximum product bound is 3.

For order $n\ge2$, put $S=\sum |x_i|^{n-1}$. The forward norm is $\max(n,S)$, since $t^j\le(1-j/(n-1))+(j/(n-1))t^{n-1}$ for $t\ge0$ by weighted AM–GM, with the endpoint powers treated directly. Under common dilation by $s>0$, inverse coefficient $c_{ij}$ of degree $j$ becomes $s^{-j}c_{ij}$. Thus each row's contribution to the condition is strictly decreasing until $s^{n-1}S=n$, because its leading coefficient is nonzero. Beyond that scale each contribution is nondecreasing, and strictly increasing if the polynomial has a nonleading nonzero coefficient. At orders three and four each cardinal numerator has at least two distinct roots, so it cannot be a pure power. Hence every shape has precisely one optimal scale, and it suffices to consider $S=4$. There the condition equals $4\max_i R_i$, and all nodes have magnitude at most $4^{1/3}<2$.

## 2. The symmetric benchmark

Write symmetric nodes as $(-B,-a,a,B)$. At optimal scale $0<a<1$ and $B=(2-a^3)^{1/3}>a$. Factoring the cardinal numerator at $+a$ as $(z+a)(z^2-B^2)$ gives row sum $(1+a)(1+B^2)/(2a(B^2-a^2))$. The outer row has numerator $(1+B)(1+a^2)$ and denominator $2B(B^2-a^2)$. The inner row is larger since $(1+a)/a>(1+B)/B$ and $1+B^2>1+a^2$. The symmetric condition is
$$
 F(a)=N/D,\qquad N=2(1+a)(1+B^2),\quad D=a(B^2-a^2).
$$
It diverges at both ends of $(0,1)$, hence attains a minimum in the interior. Since $B'=-a^2/B^2$, the sign of $F'$ is the sign of
$$
 H=(2a^3+3a^2)B^2+(-a^5+2a^4+7a^3+6a^2-2)B-(2-a^3)^2.
$$
Indeed twice this polynomial on the scale surface is $B^2(N_aD-ND_a)-a^2(N_BD-ND_B)$. In this expression partial subscripts treat both variables as independent.

Let $A,P_B,P_K$ have the following coefficient vectors, highest power first. These are the primitive integral representatives of the minimal polynomials over the rationals.

| Quantity | Coefficients | Isolating interval |
|---|---|---|
| $a_*$, root of $A$ | 3, −4, −12, 24, 135, 198, 141, 10, −12, 6, 29, 0, 0, −10 | $(0.5552395907, 0.5552395909)$ |
| $b_*$, root of $P_B$ | 3, 4, 39, 18, 40, −174, −144, −238, 285, 330, 409, −180, −264, −240 | $(1.2228992743, 1.2228992745)$ |
| $K_*$, root of $P_K$ | 36, −820, 7800, −51918, 229260, −757902, 1946229, −4509383, 7467927, −8998539, 8191840, −6121200, 2716800, −480000 | $(11.7755336772, 11.7755336774)$ |

Here is the exact elimination in the verifier. Put $P=a^3+B^3-2$. Eliminating $B$ from $P,H$ gives, up to a nonzero rational factor, $(a^3-2)A(a)$. Eliminating $a$ gives $B^3 P_B(B)$. Neither extra factor can vanish at an interior minimum. Exact root counts give a single real root of each displayed degree-13 polynomial. In particular every symmetric minimizer has the same $a$, and the scale determines $B$. For the value polynomial, the lexicographic basis of $(P,H,A)$ gives $B=g(a)$ in the field defined by $A$. The verifier checks the two defining equations after substitution, reduces $N,D$ modulo $A$, checks that $D$ is invertible there, and takes the resultant of $A$ and $tD-N$. Its primitive part is $P_K(t)$. The script checks irreducibility over the rationals and a root count of one both on the real line and in each stated interval. In particular $K_*<1472/125$.

## 3. The two-middle-row comparison

Parameterize any normalized ordered quadruple as $(m-b,k-a,k+a,m+b)$, so $0<a<b$ and $|k-m|<b-a$. Reflection allows $m\ge0$. For fixed $a$ set $B=(2-a^3)^{1/3}$ as above. For any real $z$ and $d\ge0$, the two terms $|z+d|^3+|z-d|^3$ sum to at least $(d+z)^3+(d-z)^3=2d^3+6dz^2$. Hence
$$
 B^3-b^3\ge 3(bm^2+ak^2),\quad B\ge b>a,\qquad
 B^2-b^2\ge 2(bm^2+ak^2)/B.
$$
The last inequality follows by multiplying the first by $(B+b)/(B^2+Bb+b^2)$, since $3B(B+b)-2(B^2+Bb+b^2)=(B-b)(B+2b)\ge0$.

Write $C=1+a$ and
$$
 r=\frac{C(1+B^2)}{B^2-a^2},\quad L=r-C=\frac{C(1+a^2)}{B^2-a^2}.
$$
The inverse row maximum is at least the sum of the two inner absolute coefficient numerators divided by the sum of their positive absolute denominators. To bound those numerators, put $U=b^2-m^2$; the cardinal numerator is $(z^2-2mz-U)(z-t)$, with $t$ the other inner node. At $k+a$ use the signs $(+,+,-,-)$ in descending degree, giving $(1+U)(1-t)-2m(1+t)$, with $t=k-a$. At $k-a$ use $(+,-,-,+)$, giving $(1+U)(1+t)+2m(1-t)$, with $t=k+a$. A signed sum always bounds the sum of magnitudes from below. Half the sum of these bounds is $J=C(1+b^2-m^2)-2mk$. The two denominators are $2a[b^2-(k\pm a-m)^2]$, whose average is $2aT$ with $T=b^2-a^2-(k-m)^2>0$. Consequently $K\ge 2J/(aT)$, while $F(a)=2r/a$.

Subtracting the symmetric expression and using $C(1+B^2)=r(B^2-a^2)$ gives
$$
 J-rT=L(B^2-b^2)+L m^2-2(1+r)mk+r k^2
 \ \ge A_0 m^2-2(1+r)mk+E_0 k^2,
$$
where $A_0=L(1+2b/B)>0$ and $E_0=r+2aL/B$. Wherever
$$
                         A_0 E_0>(1+r)^2
$$
holds, the quadratic form is positive definite by completing the square. Every asymmetric quadruple in that region therefore has $K>F(a)\ge K_*$. At $m=k=0$ the quadruple is symmetric and §2 applies. This comparison allows whole neighborhoods of the minimizer to be certified with strict equality conditions, even arbitrarily close to its reflection-fixed point.

## 4. Exhaustion of the domain (computer-assisted)

The exact interval computation in `verify.py` proves that every normalized ordered point either satisfies the strict determinant test in §3 or has $K>1472/125$. It covers $[0,2]^3\times[-2,2]$ in coordinates $(a,b,m,k)$; the initial node bound, ordering and reflection justify all four ranges. At each closed box it tries the following tests in order.

1. Exclude if $a\ge b$ or $|k-m|\ge b-a$ throughout the box.
2. Exclude if the sum of the four absolute cubes cannot equal 4.
3. Enclose $B=(2-a^3)^{1/3}$, and the positive-denominator formulas for $L,r,A_0,E_0$. Accept the comparison only with a strictly positive lower bound for the determinant. If either division or the root lacks a positive lower bound as required by the test, skip it.
4. For each inverse row, compute a lower bound $n$ for its exact absolute coefficient numerator and an upper bound $d$ for its absolute denominator using §1. If $4\cdot125 n>1472d$, every feasible point in the box exceeds the cutoff. This cross multiplication also works for boxes abutting colliding nodes, since the actual ordered point has a positive denominator.
5. Otherwise bisect a longest interval and process both closed children. A failure to subdivide is an assertion failure, never an accepted box.

Interval endpoints are integers in units of $2^{-30}$. Sums and negations are exact, products round the minimum down and maximum up, and the positive quotient uses the two opposite endpoints with outward rounding. Absolute values include zero whenever the interval straddles it. Integer cube roots are checked by cubing consecutive integers. Dependency between copies of a variable can widen an enclosure, which only postpones acceptance. The computation terminated with 368 ordering exclusions, 7,602 normalization exclusions, 14,165 row exclusions and 2,915 comparison boxes. Their union covers the initial box because both children include their common midpoint. There are no unresolved leaves and no sampling assumptions.

By §§2–4 the normalized minimum is attained precisely at $(-b_*,-a_*,a_*,b_*)$. The strict scale reduction in §1 gives the same uniqueness over all ordered real nodes. Reflection fixes this quadruple. The finite cover replaces a case-by-case enumeration of stationary points of the unrestricted nonsmooth objective.

## 5. Independent small-order checks

At order two let $s=|x_1|+|x_2|$. The exact condition is $\max(2,s)(1+\max |x_i|)/|x_2-x_1|$, at least $\max(2,s)(1+s/2)/s$. The latter is at least 2, with equality only at $s=2$. Equality throughout requires opposite signs and equal magnitudes, giving $(-1,1)$.

At order three write the outer nodes $m\pm b$, and the inner node $k$. Normalize $2b^2+2m^2+k^2=3$ by §1. The middle inverse row has denominator $d=b^2-(k-m)^2>0$ and numerator $1+2|m|+|m^2-b^2|$. Subtracting $5d/3$ from the numerator gives at least
$$
 2|m|-m^2/3+k^2/3+5(k-m)^2/3.
$$
This is nonnegative, and is positive unless $m=k=0$, since $|m|\le\sqrt{3/2}<6$. At $m=k=0, b=\sqrt{3/2}$ the middle row is $1+1/b^2=5/3$ and each outer row is $(1+b)/(2b^2)<5/3$. Thus the unique unrestricted optimum has condition 5. These short arguments distinguish the unrestricted statements from the symmetric calculations in Gautschi's §4.

## Verification boundary

The standalone Lean file proves the matrix inverse and its norm directly. It constructs a stationary algebraic pair by the intermediate value theorem, proves its equations and isolating bounds, and proves uniqueness of the stationary point on the symmetric curve. It also maximizes the continuous reciprocal objective on the closed interval to certify the symmetric minimum. The two-row inequality, normalization deficit and positive-definite comparison are kernel-checked. The theorem `FourNodes.condition_minimum_of_classified` states the strict condition comparison or exact node equality for a normalized chart, with the single additional hypothesis `classified a b m k`. That hypothesis says the determinant test succeeds or the condition exceeds the rational cutoff. Section 4 and the interval run establish it for every normalized ordered chart with nonnegative outer midpoint. Scale and reflection in the passage to arbitrary ordered real nodes are paper arguments. The degree and irreducibility assertions about the minimal polynomials use exact symbolic arithmetic in Python.
