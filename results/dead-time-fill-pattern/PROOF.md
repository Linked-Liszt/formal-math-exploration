# Finite pulsed exposures with fixed dead time

## T1. Count law and acquisition boundaries

Take known strictly increasing real bunch times \(t_1,\ldots,t_n\), nonnegative weights \(w_i\), flux scale \(\rho\ge0\) and fixed \(\tau\ge0\). Independent Poisson inputs of means \(\rho w_i\) give independent bits \(B_i\), with \(q_i=P(B_i=1)=1-e^{-\rho w_i}\). Multiple photons at one time occupy just one bunch. Start live. An occupied live bunch adds one count. A recorded bunch resets both counters. An occupied dead bunch resets only the paralysable counter (P). An empty bunch does nothing. The counter is live at the exact recovery time. This specifies the ideal no-pulse-height-rejection model even when \(\tau=0\).

Let \(s=(j,c)\) store the last reset index (or \(\bot\)) and total recorded count. Before bunch \(i\), set \(L=[j=\bot\text{ or }t_i-t_j\ge\tau]\). The occupied successor \(H_i(s)\) is \((i,c+1)\) if live, \((i,c)\) if dead and P, and \(s\) otherwise. Start with unit mass at \((\bot,0)\). At each step send \((1-q_i)D(s)\) to \(s\) and \(q_iD(s)\) to \(H_i(s)\), adding coincident contributions in a fresh table. After the last step sum over reset indices to get \(p_k=P(N=k)\).

**Proof.** For each prefix, partition all occupancy words by their final state. Initially the empty word has weight one. Appending a bit multiplies the product weight by its Bernoulli probability regardless of prefix, and changes the state by exactly the indicated rule. Summation over the partition gives the two transfers. Induction proves equality to the full weighted pushforward. For a terminal payoff \(f(c)\), the dual backward recurrence from state \(s\) takes the weighted sum of the two successor values with terminal value \(f(c)\). Its indicator payoff gives each bin, and it is this version that Lean identifies with the explicit product-weighted sum over all functions from Fin n to Bool. Rational times identify reset indices uniquely on a strictly ordered schedule. The Lean identity is algebraic and even allows arbitrary rational weights \(q_i\); probability uses \(0\le q_i\le1\).

A layer has at most \((n+1)^2\) states, giving \(O(n^3)\) arithmetic operations and \(O(n^2)\) working storage. Expired indices are equivalent to \(\bot\). If only moments are required, one can propagate mass, first and second raw count moments per reset index, using \((c+1)^2=c^2+2c+1\) on count increments.

For \(R\) consecutive turns concatenate the absolute times \(t_i+rT\) and run the transfers once. A counter enabled before the exposure can carry a reset into the first turn, so its initial state law must then be supplied. An already-dead counter at the gate cannot in general be replaced by a live one. Turns are independent copies under an inter-turn dark gap of at least \(\tau\), or separate physically live-start trials with independent inputs. The probability of zero counts in any live-start block is \(\prod_i(1-q_i)=e^{-\rho W}\), \(W=\sum_i w_i\), since the first occupied bunch must record. For \(W>0\) this identifies any finite flux from the law. In \(K\) independent blocks the chance of seeing no empty block is \((1-e^{-\rho W})^K\). To have at least one empty block with probability \(1-\alpha\) or greater requires \(\rho W\le-\log(1-\alpha^{1/K})\). The empty indicator has Fisher information \(W^2 e^{-\rho W}/(1-e^{-\rho W})\) per block for positive flux, by the Bernoulli information formula.

## Uniform fill, finite live-start window

Let \(n\ge1\), common occupancy \(q\), spacing \(\Delta>0\). If \(\tau\le\Delta\), both laws are binomial with mean \(nq\) and variance \(nq(1-q)\). For \(\Delta<\tau\le2\Delta\) only the immediately preceding bunch can block. The following closed forms include both edges of the exposure.

* **P.** Write \(b=q(1-q)\). The first record indicator has mean \(q\), the remaining \(n-1\) have mean \(b\). Adjacent indicators are mutually exclusive and nonadjacent indicators use disjoint bits. Thus
  \[
  m=q+(n-1)b,\qquad V=q(1-q)+(n-1)b(1-b)-2\bigl({\bf1}_{n\ge2}qb+(n-2)_+b^2\bigr).
  \]
* **Non-paralysable (NP).** Put \(r=-q,\ a=q/(1+q)\), and
  \[
  H=\frac{n-1-nr+r^n}{(1-r)^2},\qquad J=\frac{r(1-nr^{n-1}+(n-1)r^n)}{(1-r)^2}.
  \]
  Then
  \[
  m=a\left(n-\frac{r(1-r^n)}{1-r}\right),\qquad
  V=m-m^2+2a^2\left[\binom n2-(1+r)H+J\right].
  \]
  Indeed the marginal record probability satisfies \(u_i=q(1-u_{i-1}), u_0=0\), so \(u_i=a(1-r^i)\). Given a record at \(i\), bunch \(i+1\) cannot record and subsequent bits are fresh. The joint record probability at \(i,i+d\) is \(u_i u_{d-1}\) for \(d\ge1\). Sum twice over \(i,d\ge1,\ i+d\le n\) for the factorial second moment. Expanding \((1-r^i)(1-r^{d-1})\) gives the four sums \(\binom n2,rH,H,J\), with signs \(+,-,-,+\), by finite geometric summation. This proves the variance, including the deterministic endpoints.

## T2. What information about the pattern survives in the mean?

For P let \(E=\{(j,i):j<i,\ t_i-t_j<\tau\}\), \(A_i=\sum_{(j,i)\in E}w_j\). An output at \(i\) needs an occupied bunch and no occupied predecessor in its dead window. Thus its probability and the first two moments are
\[
 a_i=e^{-\rho A_i}-e^{-\rho(A_i+w_i)},\qquad
 m=\sum_i a_i,\qquad V=m-\sum_i a_i^2-2\sum_{(j,i)\in E}a_j a_i.
\]
For an edge the two record events are mutually exclusive. For a non-edge the sets of input bits determining the two events are disjoint, including at the recovery tie. This proves the formula.

For arbitrary weights the entire mean curve is classified by the finite signed multiplicities \(\sum_i(\delta_{A_i}-\delta_{A_i+w_i})\). Equality of these multiplicities is sufficient by substitution and necessary by linear independence of distinct exponentials: multiply a vanishing sum by the exponential of its smallest exponent times \(\rho\), let \(\rho\to\infty\), remove that coefficient and repeat. For two matched means the variances differ precisely where the sums of squares plus twice the edge products differ. Expansion into the same exponential basis decides equality of the entire variance curves too.

For equal weights use \(p=q_i\), \(d_i=\#\{j:(j,i)\in E\}\). The mean is \(p\sum_i(1-p)^{d_i}\). Two mean curves agree exactly when the two histograms of \(d_i\) agree, by polynomial uniqueness. The squared marginal terms then agree. The edge term is \(p^2\sum_{(j,i)\in E}(1-p)^{d_i+d_j}\), so a different histogram of edge degree sums is necessary and sufficient for different variance *curves*. They may still coincide at particular fluxes.

In the special case \(d_i\le1\), split at each long gap into runs of short gaps. Write \(e\) for the total number of short gaps and \(g\) for the number of runs containing at least one short gap. The mean is \((n-e)p+e b\), \(b=p(1-p)\). Each nontrivial run starts with one edge of product \(pb\), and its remaining edges have product \(b^2\). Hence at fixed \(n,e\), increasing \(g\) by one lowers \(V\) by \(2(pb-b^2)=2p^3(1-p)\).

**Four-bunch witness.** In units of \(\Delta\), use \(A=(0,1,2,5)\), \(B=(0,1,4,5)\) and \(\Delta<\tau\le2\Delta\). Both have \(e=2\). Pattern A has one nontrivial run, B has two. Both have \(m=4p-2p^2\) and \(V_A-V_B=2p^3(1-p)>0\) throughout \(0<p<1\). In B the two pairs each give an independent Bernoulli count with success probability \(1-(1-p)^2\). At \(p=1/2\) this yields \(V_B=3/8\), hence \(V_A=1/2\); \(m=3/2\). Four equal weights also give identical incident rates at every flux. The lead's witness concerns P. In NP the all-occupied three-bunch run records its third bunch as well, adding \(p^3\) to A's mean; B's mean stays the same.

**Minimality by maximum number of positive-weight bunches per pattern.** Even with unequal weights, two fills of at most three bunches each cannot do this within the designated P model. The common curve gives \(W=m'(0)\) from the marginal formula, hence fixes \(P(N=0)\). If both counts have support in \(\{0,1,2\}\), this and the mean fix the whole law: \(P(N=2)=m-1+P(N=0)\). The only way to reach three counts is to have three mutually separated bunches. Its high-flux mean tends to three. To share this limit the other fill also needs three mutually separated positive-weight bunches, since at high flux every such bunch is occupied. For these fills \(m=3-\sum_i e^{-\rho w_i}\) determines the multiset of weights by exponential independence and hence the independent Bernoulli sum law. Zero-weight bunches can be deleted. This proves minimality without a grid search.

## T3. Which part of the mean can be inverted?

For NP, every positive-weight pattern is strictly increasing at every finite flux (\(W>0\)). For fixed bits the counter greedily takes the earliest occupied time, then the earliest time at least \(\tau\) later, and repeats. This maximizes the cardinality of a separated subset: replace the first time in an optimum by the earliest available, preserving later feasibility, then induct. Adding occupied times cannot reduce the optimum. For independent bits, \(\partial m/\partial q_i\) is the expected increase when forcing bit \(i\) from empty to occupied, by multilinearity. It is at least the probability that all other bits are empty. Since \(q'_i=w_i e^{-\rho w_i}\), summation gives \(m'(\rho)\ge W e^{-\rho W}>0\). At high flux the curve approaches the greedy count for all bunches occupied, and inverse sensitivity can be poor. If \(W=0\), all counts vanish.

For P the exact slope for any schedule is
\[
 m'(\rho)=\sum_i[(A_i+w_i)e^{-(A_i+w_i)\rho}-A_i e^{-A_i\rho}].
\]
For \(W>0\) this is analytic with \(m'(0)=W\). On any interval of positive length the mean is injective exactly when the slope has one weak sign throughout: a continuous injective real function on an interval is strictly monotone, and a one-sign analytic derivative here cannot vanish on an open subinterval. A regular inverse needs nonzero slope. There is always a low-flux increasing branch. Its end, if any, is the first sign change, and the inverse delta method can fail at a stationary point even when the curve remains injective. No universal experimental cutoff follows.

For the four-bunch P pair with unit weights put \(x=e^{-\rho}\). Then \(m=2(1-x^2)\), strictly increasing for every finite flux, with slope \(4x^2\). The inverse is \(-\tfrac12\log(1-m/2)\) for \(0\le m<2\). Both NP curves are globally injective by the preceding argument. As a short P example that *does* roll over, the isolated three-bunch chain has \(m=3p-2p^2\), peaking at \(p=3/4\); both \(p=3/5\) and \(9/10\) give \(27/25\).

**Hybrid singlet plus train.** Take one bunch of weight \(h>0\) in units of the train-bunch weight, separated by at least \(\tau\) from a train of \(L\ge1\) equally spaced unit bunches, and preserve isolation across the turn boundary. Let \(k\) be the number of predecessors within range for the final train bunch, i.e. the number of \(d=1,\dots,L-1\) with \(d\Delta<\tau\). In P the train marginals are \((1-x)x^{\min(i-1,k)}\). Their sum telescopes to \(1-x^k+(L-k)(1-x)x^k\). Add \(1-x^h\) for the singlet. For \(k=0\) the curve is strictly increasing. For \(k\ge1\) its slope is \(x^k D(x)\), where
\[
 D(x)=h x^{h-k}+B x-C,\qquad B=(k+1)(L-k),\quad C=k(L-k-1).
\]
This is an exact branch test on \(0<x\le1\). At \(x=1\), \(D=h+L>0\). If \(h\ge k\), \(D\) is strictly increasing in \(x\); there is exactly one roll-over iff \(D(0+)<0\), and otherwise global injectivity. If \(h<k\), \(D(0+)=+\infty\) and its minimum on this interval is attained at
\[
 x_0=\min\{1,[h(k-h)/B]^{1/(k-h+1)}\}.
\]
This follows by differentiation. A negative minimum gives two sign changes (a maximum and a minimum as flux increases); a nonnegative minimum gives global injectivity, including a possible zero slope at tangency. The NP hybrid is globally injective.

For the table's \(L=32,k=1,h=4\), \(D=4x^3+62x-30\). Its unique root \(x_*\) lies strictly between \(47/100\) and \(48/100\) by substitution. The rising branch is \(0\le\rho<-\log x_*\), the falling branch \(\rho>-\log x_*\). The peak can be included as an endpoint for injectivity only. Every recorded mean strictly between the limiting value 2 and the peak occurs at two finite fluxes. The illustrative point \(x=9/10\) is on the rising branch.

For a concrete conditioning criterion, write the slope in observed-rate versus incident-rate units as (m'/W). If an analysis adopts a minimum slope of 0.2 on the rising branch, as in the software convention discussed by Trueb et al., the P witness passes exactly for exp(−2ρ) ≥ 0.2. The illustrative P hybrid passes exactly where x(4x³ + 62x − 30) ≥ 36/5. Both P operating points used for the witness and the hybrid table pass this particular cutoff. It is a choice of tolerance, separate from mathematical injectivity.

## T4. Rate uncertainty for an inverse-mean correction

Take \(K\) independent copies of one live-start block, with mean \(m\), variance \(V=\sum k^2p_k-m^2\), and \(\hat\rho=m^{-1}(\bar N)\) on a specified branch. At an interior flux with \(m'\ne0\), the CLT and derivative of the inverse give asymptotic variance coefficient \(V/(m')^2\) for \(\sqrt K(\hat\rho-\rho)\). The first-order variance is \(V/[K(m')^2]\). This is local propagation; a finite-sample mean can lie outside the branch image, so an implementation must specify how out-of-range estimates are reported. For correlated turns use the entire concatenated block's \(m,V,m'\), or a covariance-aware long-run variance.

Differentiate each forward transfer \(pD\) as \(pD'+p'D\), starting with zero derivative. For the two branches \(p'=\mp w_i e^{-\rho w_i}\) (minus for empty). Sum \(k p'_k\) for the slope. In counts per block the corrected mean estimate is \(W\hat\rho\); for incident rate it is \(W\hat\rho/T_{\rm block}\). Multiply the variance by \(W^2\) or \((W/T_{\rm block})^2\) respectively.

Two Poisson conventions give different variance ratios:

* Propagating a Poisson **raw-count** variance through the same inverse gives a ratio of actual to naive \(F_{\rm raw}=V/m\).
* Assigning Poisson variance to the **corrected incident count** gives a ratio \(F_{\rm corr}=WV/[\rho(m')^2]\), the same ratio for rate or count under consistent exposure scaling.

At the four-bunch witness, \(\rho=\log2,\ W=4,\ m'=1\). The first-order variances of corrected photons per block are \(8/K\) and \(6/K\). Relative to corrected-count Poisson, the variance factors are \(2/\log2\) and \(3/(2\log2)\); relative to propagated raw Poisson they are \(1/3\) and \(1/4\). Standard-error factors are the respective square roots. The same inverse calibration thus gives A a standard error \(\sqrt{4/3}\) times B's. The numerical table for other patterns is in README.md.
