# Source check

**Original wording.** The operative clause of So's Conjecture 7.3 reads “If \(S(G_1)\ne S(G_2)\) then \(\mathrm{sp}(G_1)\ne\mathrm{sp}(G_2)\), hence \(G_1\) and \(G_2\) are not isomorphic.” The next paragraph deduces the count \(2^{\tau(n)-1}\). The distinction matters because proving that distinct symbols give nonisomorphic graphs settles the count while leaving open the possibility of a cospectral pair. Li and Liu credit the isomorphism implication to Klin and Kovács. [So, Conjecture 7.3](https://doi.org/10.1016/j.disc.2005.11.006) · [Li and Liu, discussion following Conjecture 1](https://arxiv.org/html/2402.04067v1)

**Translation.** Li and Liu's Conjecture 1 writes the spectral implication as \(S_1\ne S_2\implies\mathrm{spec}(\mathrm{Cay}(\mathbb Z_n,S_1))\ne\mathrm{spec}(\mathrm{Cay}(\mathbb Z_n,S_2))\). Each proper divisor \(d\) belongs to its own gcd shell, and those shells are disjoint, so distinct divisor sets give distinct symbols. In the Fourier eigenvalue indexed by \(k\), writing a shell element as \(du\) makes its shell sum run over the units modulo \(n/d\). This gives precisely \(c_{n/d}(k)\). The spectrum keeps all multiplicities, including contributions from different gcd classes sharing an eigenvalue. [Li and Liu, §1 and Lemma 2.1](https://arxiv.org/html/2402.04067v1) · [Jiang and Yang, §§1–2](https://arxiv.org/html/2609.20072v1)

**Families reported in the sources.** All references checked 2026-11-26. In the following, \(p<q<r\) are primes and exponents are positive.

- Li and Liu's Theorem 1.2 collects the unrestricted divisor-set results for prime powers, \(pq\), \(pq^k\), \(p^2q\), and \(pqr\). Part (c) also lists a squarefree result with a restriction on both divisor sets. [Theorem 1.2](https://arxiv.org/html/2402.04067v1)
- Their Theorem 1.3 covers \(p^3q\), \(p^2q^2\), and two separated-prime families. Write \(m=\prod_{i=1}^s p_i^{a_i}\) with increasing odd primes and \(s\ge2\). If every proper prefix product is strictly smaller than the next prime, the theorem applies to both \(m\) and \(2m\). [Theorem 1.3](https://arxiv.org/html/2402.04067v1)
- Jiang and Yang's September 2026 preprint states the full \(p^a q\) result, including \(p=2\) and disconnected graphs. Together with the earlier \(pq^k\) result this covers either prime occurring to the first power. These are theorem-statement checks. I did not audit the proofs or find a general resolution in these sources. [Jiang and Yang, Theorem 1.1](https://arxiv.org/html/2609.20072v1)

**Computational coverage.** So reports computing every symbol for orders less than 100, hence through 99 in the requested range. Searches for a subsequent contiguous computational bound using “So's conjecture”, “integral circulant”, “computer”, and “up to” did not identify a higher published endpoint. The lead separately reports the isolated orders 210, 330, 390 and 462. This attempt exhaustively covered zero orders and tested zero structured pairs. The source mismatch triggered the specified stop before search, so there is no run to replay or witness to check. [So, paragraph preceding Conjecture 7.3](https://doi.org/10.1016/j.disc.2005.11.006) · Existing repository check

## Reconstruction proof

**Theorem 1.** Let $q$ be an odd prime, $b\ge1$, and $m\ge2$ coprime to $q$.
Suppose the indexed weights $\varphi(s)$, for $s\mid m, s>1$, have distinct
subset sums. Then the ordinary spectrum at order $mq^b$ determines every shell bit.

In particular, take $m=p^a$. The nontrivial weights are
$(p-1),p(p-1),\ldots,p^{a-1}(p-1)$. Each exceeds the sum of its
predecessors, which for the term at index $i\ge1$ is $p^{i-1}-1$.
This includes $p=2$ because the trivial character has been removed.
Either of two distinct primes can be designated $q$ provided it is odd.
**This proves So's conjecture for every $p^a q^b$, with unrestricted positive
exponents and unrestricted divisor sets.** Another example is $15\cdot7^b$,
since the three nontrivial weights on order 15 are $2,4,8$.

### Proof

1. **Coordinates.** Index the shells by additive order $t=n/d$.
   Under the Chinese remainder isomorphism, the symbol is given by bits
   $f_j(t)$ for $t\mid m$, $0\le j\le b$, specifying the shell of order
   $tq^j$. Only $f_0(1)$ is forbidden. A frequency on the first factor
   of character order $s\mid m$ has multiplicity $w_s=\varphi(s)$.
   Write $M_{st}=c_t(m/s)$, so $Mf_j$ gives the Fourier values of
   the $j$-th fibre on the first factor. The trivial character is $s=1$.

2. **Layers.** Set $f_{b+1}=0$, $u_j=f_j-f_{j+1}$, and
   $$
       E_h=\sum_{j=0}^h q^j M u_j,\qquad E_{-1}=0.
   $$
   For a frequency $k$ on the second factor, put $h=\min(v_q(k),b)$,
   taking $h=b$ at zero. Its vector of eigenvalues on the first factor
   is exactly $E_h$. Indeed, the order-$q^j$ Ramanujan sums are
   $1$ at $j=0$, $q^j-q^{j-1}$ for $1\le j\le h$,
   $-q^h$ for $j=h+1\le b$, and zero thereafter. Collecting coefficients
   gives the displayed telescoping sum. The full histogram contains
   $w_s\varphi(q^{b-h})$ copies of $E_h(s)$ from that pair of classes.
   Let $K$ be its largest eigenvalue. The trivial character gives the degree
   $K=E_b(1)$, since the absolute value of every character sum is at most
   the number of selected group elements. This holds for disconnected graphs too.

3. **Recover the labelled residues.** Suppose layers below $h$ have been
   reconstructed and their exact contributions subtracted from the histogram.
   For each $i\ge h$, $E_i(s)\equiv E_h(s)\pmod{q^{h+1}}$.
   Fold the remaining histogram by eigenvalue residue modulo $q^{h+1}$.
   There are $q^{b-h}$ surviving second-factor frequencies per first-factor
   frequency, namely the multiples of $q^h$. Divide every folded
   multiplicity by $q^{b-h}$. Each resulting count is now a subset sum
   of the weights $w_s$ for first-factor classes sharing that residue.
   Remove **one** copy at $K\bmod q^{h+1}$, the known residue of $E_h(1)$.
   Distinct subset sums on the remaining classes identify the full set of
   labels contributing to each residue. Thus every $E_h(s)\bmod q^{h+1}$
   is known, even for coincident eigenvalues and even when other characters
   share the degree.

4. **Recover the signed bits and the exact layer.** Subtract the previously
   known $E_{h-1}(s)$ and divide by $q^h$. This determines $M u_h$
   modulo $q$. The integer matrix $M$ satisfies $M^2=mI$.
   To see this, extend any vector $v_t$ to the even function
   $F(x)=v_{\operatorname{ord}(x)}$ on the cyclic group of order $m$.
   Its unnormalised Fourier transform at frequency $k$ of order $s$ is
   $\sum_t c_t(k)v_t=(Mv)_s$. Applying the same transform twice gives
   $mF(-x)=mF(x)$ by character orthogonality. Since $q\nmid m$, multiplication
   by $m^{-1}M$ modulo $q$ recovers $u_h\bmod q$.
   Its entries are in $\{-1,0,1\}$, which are distinct modulo the odd prime $q$.
   This recovers $u_h$ over the integers, hence $E_h$ exactly. Subtract its
   contribution from step 2 and repeat through $h=b$.

5. **Read the symbol.** Since $f_{b+1}=0$, summing the signed differences
   backwards gives all $f_j$. Every step used only the given ordinary
   multiset and $m,q,b$. This proves injectivity. In particular, the
   procedure never assumes that a multiset labels its own Fourier modes.

At $n=12$, take $D=\{2,3\}$, with shell orders 6 and 4. The ordinary
histogram has multiplicities $2,2,1,6,1$ at values $-3,-2,0,1,4$.
For $m=4,q=3$, folding modulo three and dividing by three gives counts
one at residue zero and three at residue one. Remove the degree residue
$4\bmod 3=1$. The remaining counts identify the order-two character
(weight one) at residue zero and the order-four characters (weight two)
at residue one. The first exact layer in character orders $1,2,4$ is
$(1,-3,1)$. Subtracting it with the second-factor multiplicity two leaves
one copy of 4, one of 0 and two of $-2$ for the last layer.

For $m=p^a$ this also gives a reconstruction algorithm polynomial in
$\log n$ when the factorization and the compressed histogram are given.
There are at most $(a+1)(b+1)$ histogram entries and $b+1$ passes. At each
pass the folded counts can be decoded greedily in decreasing weight order,
and the base transform uses an $(a+1)$-square integer matrix. The local
prime-power formula supplies its entries directly. All integers in these
operations have $O(\log n)$ bits.

### A second extension for large primes

**Theorem 2.** If spectral uniqueness holds at order $m\ge2$, it holds at
$mq^b$ for each prime $q>m$ and every $b\ge1$. Here there is no subset-sum
hypothesis on $m$. For example the finite check at 60 yields the four-prime
family $60q^b$ for every prime $q>60$.

Use the same CRT coordinates and put $A_j=Mf_j$. At second-factor frequency
zero the values are
$$
 Z(s)=A_0(s)+(q-1)\big(A_1(s)+qA_2(s)+\cdots+q^{b-1}A_b(s)\big).
$$
Remove one copy of the degree $K=Z(1)$ from the full spectrum. Each
nontrivial second-factor character order has multiplicity divisible by $q-1$.
Only $m-1<q-1$ first-factor frequencies remain in the trivial second-factor
slice. Taking the least nonnegative residue of each remaining multiplicity
modulo $q-1$ therefore gives the multiset of the $Z(s)$ at nontrivial
first-factor frequencies, including coincidences.

Decode $K$ separately. Its first digit is an integer in $[0,m-1]$,
and later digits are in $[0,m]$, so the first radix $q-1$ and subsequent
radices $q$ determine every digit. For a nontrivial first-factor character
$\chi$, its sum on the full group is zero. Therefore
$\left|2A_j(\chi)\right|\le m$, by summing $(2f_j-1)\chi$ over the group.
For $j=0$ the bit at zero is absent and the sum of $\chi$ over nonzero
elements is $-1$, giving $\left|2A_0(\chi)+1\right|\le m-1$.
Thus the possible first digits lie in an interval of length $m-1<q-1$;
the later digits lie in an interval of length $m<q$. Taking a residue,
selecting its unique representative in the specified interval, subtracting
it and dividing by the radix recovers each digit of each $Z$.
Taking digit multisets and restoring the digits of $K$ gives all the
ordinary spectra of the fibres on order $m$.

A fibre may contain the identity. Its eigenvalue sum is $m f_j(1)$ by
orthogonality, so its loop bit is determined. Subtract this bit from every
eigenvalue to obtain the spectrum of a loopless symbol. The hypothesis at
order $m$ now recovers each fibre, proving the claim. The argument includes
the boundary $q=m+1$.

At order $1680$, for example, peeling $7$ leaves base order $240$.
The nontrivial character orders $3,4,6$ each have multiplicity two, so
the same folded count can represent three different singleton classes.
Peeling $3$ or $5$ likewise leaves repeated weights, and the large-prime
inequality fails in all three directions. This is where the two recovery
arguments stop on a concrete highly composite order.

### Source comparison

Checked 2026-11-26. The unconditional two-prime-power statement above includes
cases beyond the theorem statements cited in the source check. Jiang and Yang
also cite Zhang, whose paper uses the term *integral spectral Adàm property*.
Zhang proves the case of two squared primes and conditional families, including
odd $p^2q^b$ under an arithmetic restriction. His adjacent-row congruence
(Lemma 5.3) is closely related to the layer identity used here. The extra step
here is to subtract the exact earlier layers, fold the residual ordinary
spectrum by eigenvalue residue, and normalize the counts before assigning
first-factor labels. The search for prior work included the ISAP terminology,
two-prime orders, and spectral Ádám results. Priority has not been independently
established. [Zhang, §§5–7](https://arxiv.org/html/2310.11545) ·
[Li and Liu, Theorems 1.2–1.3](https://arxiv.org/html/2402.04067v1) ·
[Jiang and Yang, §1](https://arxiv.org/html/2609.20072v1)

## Exact search methods

**Full-symbol enumeration.** Python generates the columns $c_{n/d}(g)$ by
the divisor–Möbius formula for every proper divisor $d$, with row weights
$\varphi(n/g)$. One C++17 process enumerates each half of the columns and
groups its partial row vectors by degree. Combining half-vectors whose
degrees sum to $k$ enumerates every symbol of degree $k$ once. Distinct
degrees cannot collide. If $k>(n-1)/2$, take graph complements on *both*
sides of a hypothetical collision. The trivial eigenvalue becomes $n-1-k$,
and every other eigenvalue $\lambda$ becomes $-1-\lambda$. This is reversible
even when another eigenvalue equals the degree. The middle degree, when
integral, is enumerated in full.

Within a degree bucket the sorting key is $\sum_g\varphi(n/g)H(v_g)$ modulo
$2^{64}$ for a fixed integer mixing function $H$. Equal full profiles must
have the same key. The program compares the complete sorted value–multiplicity
maps of every pair tied on the key. Thus the exclusion has no probability of
a false negative from hashing. It also checks the number of symbols represented
against the binomial sum for each order. In sparse mode it disables the
complement reduction and enforces a cardinality limit across both halves.

**Exchange of two eigenvalues.** Independently of graph density, test all
exchanges of values $u$ and $u+K$ ($K>0$) on two disjoint, nonempty sets of
nontrivial character-order classes, with at most four changed classes in
total. Their total multiplicities must agree. Let $\epsilon$ be $+1$ on the
first set, $-1$ on the second and zero elsewhere. Using the matrix $M$ of
Theorem 1 on the full order, a change in the symbol must be
$\delta=(K/n)M\epsilon$, since $M^2=nI$. All nonzero entries of $M\epsilon$
must therefore have one absolute value $L$ dividing $n$, with $K=n/L$.
If this survives, the initial bit is forced to zero where $\delta=1$ and
to one where $\delta=-1$. On the remaining free bits require all the first
rows to attain a common value and all the second rows to exceed it by $K$.
The verifier solves these integer linear equations in binary variables by
branching, with suffix interval and divisibility bounds. A solution would
be checked against both exact profiles. This test admits arbitrary common
background shells and excludes only the specified two-value exchanges.

**Two class transpositions.** Also take two distinct swaps of nontrivial
character rows, each swap preserving the totient weight. They can overlap
(a three-cycle) or be disjoint (two possibly different eigenvalue gaps).
For these swaps $(s,t)$ and $(r,u)$, the change in the shell indicator lies
in the rational span of the two independent columns
$M_{\cdot,s}-M_{\cdot,t}$ and $M_{\cdot,r}-M_{\cdot,u}$ by Fourier inversion.
Choose two independent pivot rows. Only eight nonzero ternary pivot pairs
are possible, and Cramer's rule reconstructs the entire proposed difference
without rounding. After the ternary test, impose $M(x+\delta)=P Mx$ on the
moved rows with the same binary solver, where $P$ is the tested permutation.
The opposite composition is its inverse and is covered by reversing the two
symbols. These exclusions are independent of how many shells the symbols
share.

## Kernel and independent decoder checks

The main theorem in [Check.lean](Check.lean) starts with any two subsets of
`Nat.properDivisors` and compares the two ordinary multisets indexed over
`Finset.range n`. The file defines the Ramanujan sum using mathlib's integer
Möbius function. The bridge to the layer argument proves multiplicativity,
expands the prime-power coefficients, and counts each gcd class by its
totient. The kernel proof recovers the base transform by taking consecutive
valuation differences and cancelling powers of $p$ modulo $q$, an arithmetic
alternative to the Fourier inversion in the written proof. The final theorem
handles either naming of the primes. Lean reported
`[propext, Classical.choice, Quot.sound]` for both the coordinate theorem and
the original divisor-set statement. The general subset-sum criterion for $m$
and the separate large-prime extension above have written proofs.

Decoder tests used the full divisor–Möbius formula to generate each compressed
input spectrum and compared the recovered shell set with the generating set.
The implemented layer decoder uses greedy subset recovery for superincreasing
weights. The written criterion also permits a general distinct-subset-sum list.
The first decoder tested every symbol at $n=72,108,216,675,225,735$. The
large-prime decoder tested every symbol at $500,156$. The run also tested
1,082 inputs at $1,679,616$, 1,025 at $2,100,875$, 1,025 at $26,364$, and
1,037 at $223,260$, comprising the empty, full and singleton symbols and 1,000
seeded masks at each order. The large-prime tests included $q=m+1$ and
recovered looped fibres by base-spectrum lookup. Combined runtime was 2.13 s.

## Finite search coverage

### Direct enumeration

The exact set of 600 directly enumerated orders in the main run is
$2\le n\le3000$, $\tau(n)\le32$, excluding precisely the following skip filter.

* Prime powers, two-prime orders with either exponent one or both exponents
  two, and squarefree orders with exactly three primes.
* Odd $m$ and $2m$ where $m$ has at least two distinct odd primes and each
  proper prefix product of its increasing prime powers is smaller than the
  next prime.

This is the predicate `known(n)` in the verifier. Its scope is the
unconditional theorem families used to schedule the search. Conditional
results may overlap a searched order. Separately, direct enumeration covered
$n=1260,1440$, both with $\tau(n)=36$.

| Orders | Count | Symbols visited | Symbols represented, including complements | Seconds |
|---|---:|---:|---:|---:|
| Main filter, 2–839 | 125 | 323,067,910 | 646,135,808 | 20.90 |
| Main filter, 840–2519 | 362 | 16,892,176,490 | 33,784,352,768 | 1088.39 |
| Main filter, 2520–3000 | 113 | 8,417,281,051 | 16,834,562,048 | 182.37 |
| 1260 | 1 | 17,179,869,184 | 34,359,738,368 | 1387.20 |
| 1440 | 1 | 17,179,869,184 | 34,359,738,368 | 709.30 |

There were zero full fingerprint ties. Later runs save sorting time in
large degree buckets by retaining only keys whose low bits occurred at least
twice. Equal keys always survive that reduction. On $n=720$ the optimized
scan repeated the same coverage and result in 5.47 s. Timings in the table
are the original wall times, with compilation included in batch times.

### Even and odd connection shells

For $n=2dm$ with $d$ a power of two and $m$ odd, the even connections
form a loopless symbol $E$ on $N=n/2$. The odd connections choose a symbol
$B$ on order $m$, possibly containing its identity. In additive-order
coordinates its columns are $2dt$ for $t\mid m$. Write $B_s$ for its
labelled Fourier values of weights $w_s=\varphi(s)$. Every frequency of
$E$ lifts twice. On the two lifts of each odd-order class $s\mid m$, an
eigenvalue $y_s$ of $E$ becomes $y_s+dB_s$ and $y_s-dB_s$. All other
eigenvalues of $E$ are duplicated. This follows from the local Ramanujan
sum $c_{2d}(k)=0,\pm d$ on the orders used here.

The trivial character and the parity character are the two singleton
classes on $n$. Remove one copy of the degree, then take multiplicities
modulo two to recover the parity character value. These two values are
$\deg(E)\pm d B_1$, respectively. Thus cospectral inputs have equal
$\deg(E)$ and equal $B_1$. Complementing both full graphs interchanges
the two halves of the even-degree range. Here $N$ is even, so
$\deg(E)<N/2$ suffices.

**Different even symbols.** In each residue modulo $d$ compute the count
and sum of the entries in the spectrum of $E$. Both numbers double in the
full graph for every $B$, because the two lifts stay in the same residue
and their sum is $2y_s$. Within each degree bucket the verifier groups
even masks by a 64-bit linear combination of these counts and sums. For
each repeated key, compare full spectra for the possible odd masks.
The engine uses separate $B_1$ buckets when all odd masks are admitted.
Exact histograms settle any tie in the final key.

An optional speedup for tied groups compares the weighted histograms of
the unaffected rows of $E$ and $E'$. An excess of $k$ at value $v$ needs
at least $2k$ exceptional entries there on the opposite side. The $s=1$
entries agree from the known degrees. A remaining class can supply $w_s$
if a realizable absolute shift hits $v$ and up to $2w_s$ for a zero shift.
At a given value the release verifier tests the subset sums of these
available weights from both sides, ignoring dependencies between choices.
If the scaled target exceeds the bitset range it retains the candidate.
Within each residue the sum of the positive excesses is bounded by the
total opposite exceptional weight there. Across all residues this bound
is $m-1$. The sum of the two unaffected histograms' weights is fixed on
each side, so the total positive and total negative excess agree. Discard
an even candidate only if every possible partner fails a necessary bound.
For each surviving partner, an odd mask on the deficient side must supply
at least one exceptional entry at every deficient value. The verifier
intersects the precomputed sets of masks that can hit those values, then
takes the union over partners before comparing full keys. It checks the
single-value and mask-support filters on explicitly realizable differences
for each odd degree containing two or more masks.

There is a further complement on the odd factor alone. Replacing both
odd symbols by their complements sends every $B_s$ for $s>1$ to $-B_s$,
which preserves the pair of shifted values for that class. It replaces
both equal odd degrees by $m-B_1$, keeping the two singleton contributions
equal on the two sides. Since the loop bit is $B_1\bmod2$, the distinct-even
comparison can take both odd symbols loopless.

For $d\le4$, $m\le800$ and $\tau(m)\ge9$, another filter uses the second moment
within each residue. The full second moment there, divided by two, is
$$
   \sum_{j:\,v_j\equiv r} w_j v_j^2
     + d^2\sum_{s:\,y_s\equiv r}w_s B_s^2 .
$$
The first sum is over the whole even spectrum. The $s=1$ term cancels
between candidates of common even and odd degree. For each subset of
the remaining character classes, tabulate every attainable weighted sum
of squares over all canonical odd masks. The required difference between
two such sets of values must occur in each residue. At $d=4$, the verifier
also combines the moments for residues $1,2,3$ with coefficients
$1,2^{20},2^{40}$, omits the common singleton correction and adds a function
of the odd degree. This modular key is only a necessary condition. Any
overflow or coincident key retains candidates for the full comparison.
For the four largest
exceptional weights, each proposed shift must also put both of its entries
at values where the opposite side can supply their weight in addition to
any fixed baseline excess. The upper supply is the opposite unaffected
histogram plus every exceptional class able to hit the value. These
conditions preserve all true pairs. The verifier constructs equal synthetic
histograms from different centres and odd masks by balancing their difference
with even multiplicities, and checks that all filters retain the chosen masks.

**Identical even symbol.** Cancel all unaffected rows. Each remaining
centre $y_s$ is the Fourier transform on $m$ of integers $e_t$,
$t\mid m$. Each $e_t$ sums selected even-factor shell sizes
$1,1,2,\ldots,d/2$, hence $0\le e_t\le d$. Changing $e_1$ translates
all centres equally. Set $e_1=0$ and check all $(d+1)^{\tau(m)-1}$
remaining configurations and every pair of distinct odd masks of the
same degree. Every such configuration can be realized using the indicated
shell sizes. A prospective witness goes through a separate check at all
$n$ frequencies by the divisor–Möbius formula. The verifier checks the
number of visited even masks by subset-sum dynamic programming and checks
the split formula against the original formula on 36 symbols per order.

For odd factors with at least nine divisors, the replay can first exclude
pairs of odd masks for every choice of centres at once. For two odd masks
of equal degree, a class where $|B_s|=|B'_s|$ cancels. Each remaining class
contributes a translate of the Laurent polynomial
$w_s(X^{|B_s|}+X^{-|B_s|}-X^{|B'_s|}-X^{-|B'_s|})$ to the histogram
difference, in units of $d$. Allow each centre to translate freely. Start
with one row at zero. To cancel a nonzero coefficient at a position, some
unused row must place an opposite term there. Try each such placement.
A coefficient exceeding the total available opposite mass, or indivisible
by the gcd of remaining weights, rules out the branch. Whenever the residual
is empty, the remaining rows may again be translated together to anchor one
at zero. This reasoning also applies when original centres have different
residues modulo $d$, since rows in different residues cannot cancel one
another. If all placements fail, the odd pair is impossible for every even
symbol. The recursion allows 120 nonterminal nodes per pair. Reaching the limit retains the odd pair
for the usual centre check.

The following are complete even/odd searches. The fourth column counts
even symbols after complement reduction, and every odd symbol is allowed.
The number of full symbols certified at an order is $2^{\tau(n)-1}$.
The trials at 420 and 540 also agree with direct enumeration. Timings
below are wall seconds for each order from the first completed run.
At 1980 the first run evaluated 6,203,301,888 full keys for repeated
even masks. Replaying with the single-value supply bound reduced this
to 551,276,544 keys and 14.99 s. The replay with subset-sum and mask-support
tests evaluated 430,742,002 keys in 23.18 s. All three runs agreed.

| $n$ | Full symbols | Centre configurations | Even symbols | Seconds |
|---:|---:|---:|---:|---:|
| 420 | $2^{23}$ | 2,187 | 16,384 | 0.02 |
| 540 | $2^{23}$ | 2,187 | 16,384 | 0.02 |
| 1680 | $2^{39}$ | 4,782,969 | 1,073,741,824 | 40.52 |
| 1800 | $2^{35}$ | 390,625 | 33,554,432 | 3.73 |
| 1980 | $2^{35}$ | 177,147 | 4,194,304 | 117.08 |
| 2016 | $2^{35}$ | 1,419,857 | 268,435,456 | 7.19 |
| 2100 | $2^{35}$ | 177,147 | 4,194,304 | 94.12 |
| 2160 | $2^{39}$ | 4,782,969 | 1,073,741,824 | 42.50 |
| 2340 | $2^{35}$ | 177,147 | 4,194,304 | 102.64 |
| 2400 | $2^{35}$ | 1,419,857 | 268,435,456 | 6.96 |
| 2640 | $2^{39}$ | 4,782,969 | 1,073,741,824 | 35.23 |
| 2700 | $2^{35}$ | 177,147 | 4,194,304 | 87.11 |
| 2772 | $2^{35}$ | 177,147 | 4,194,304 | 77.22 |
| 2880 | $2^{41}$ | 39,135,393 | 17,179,869,184 | 812.33 |
| 2940 | $2^{35}$ | 177,147 | 4,194,304 | 47.58 |

Together the two direct-enumeration tiers visited 59,992,263,819 symbols
and represented 119,984,527,360. An independent accounting pass generated
the divisor count by trial division at every order through 3000, reapplied
the stated prior-family criterion, and compared the resulting order sets
with the completed run logs. The skip filter covers 2,383 of these 2,999
orders. Direct enumeration covers 602 orders outside the filter. The
even/odd searches, including 2520 below, cover 14 additional orders.
The separate full decoder test at 225 also revisits a literature-covered
order. **Every integer from 2 through 3000 is accounted for.** Combining
this finite result with Theorem 2 gives the written corollary that every
$mq^b$ with $2\le m\le3000$, $q>m$ prime and $b\ge1$ has spectral uniqueness.

**The order 2520.** Here $d=4$, $m=315$ and $\tau(m)=12$. There are
$2^{47}$ full symbols. For a fixed even symbol, 31,388 pairs of different
odd masks have equal degree. Free translations already exclude 16,052
pairs. The comparison of the remaining 15,336 pairs over all 48,828,125
centre configurations found zero full-key ties. This covers all pairs
with the same even symbol, for every even degree. The distinct-even
checks were divided into disjoint intervals. Each row also settles the
complementary degrees $1259-e$ for the even degrees $e$ shown.

| Even degree $e$ | Even symbols visited | Repeated even keys (masks) | Full keys evaluated | Seconds |
|---|---:|---:|---:|---:|
| 0–191 | 181,285,600 | 1,331,025 | 1,927,454,720 | 1336.01 |
| 192–319 | 1,784,808,272 | 17,379,345 | 18,109,201,840 | 819.92 |
| 320–335 | 430,827,856 | 3,824,913 | 119,019,596 | 36.58 |
| 336–511 | 7,845,314,072 | 59,191,986 | 843,429,032 | 515.85 |
| 512–629 | 6,937,633,384 | 62,230,981 | 401,252,364 | 416.35 |

The first interval includes the global same-even comparison in its time.
It used the single-value capacity bound. The second interval used the
subset-sum and odd-mask support filters. In the later replay the same
per-residue second moments also provide a first fingerprint of each
even/odd candidate before computing the full weighted-profile key.
At degrees 320–335 the moment pass processed 912,028,838 candidate keys,
and at 336–511 it processed 7,808,220,173.
The five intervals partition every degree from 0 through 629. Their
even-mask counts sum to $2^{34}$, exactly half of the $2^{35}$ even
symbols. Complementation supplies the other half, and there are $2^{12}$
odd symbols. All $2^{47}=140{,}737{,}488{,}355{,}328$ full symbols are
therefore covered. There were zero final profile-key ties. The order took
3,124.71 s across the five runs, excluding compilation.
The final verifier also repeated all-symbol checks at 420, 540, 1800 and
1980 in 14.96 s including compilation. Its direct scan repeated the four
orders outside the skip filter through 99 in 0.60 s.

### Searches with restricted coverage

At $n=1260,1680,2160,2520,5040,7560$ the verifier also enumerated every
symbol of at most five shells and compared it to every other such symbol.
The counts in ascending order of $n$ were 384 168, 667 928, 667 928,
1 729 648, 5 495 792 and 7 666 240. All 16,611,704 symbols had distinct spectra
within their order. This scan took 2.14 s.

The two-value exchanges on up to four changed classes and products of
two weight-preserving transpositions described above were checked at
$840,1260,1440,1680,2160,2520,5040,7560,15120,27720,55440,83160$.
Every candidate failed the inverse ternary test before the binary
background search. For example, at 83,160 there were 149,858 balanced
two-value patterns and 13,861 two-transposition patterns. All twelve
orders together took 1.43 s. These checks allow all common background
shells. Beyond 3000, orders 5040 and 7560 received both the sparse search
and the two exchange tests. Orders 15,120, 27,720, 55,440 and 83,160
received only the exchange tests. The four larger seeded decoder tests are
listed separately above.
