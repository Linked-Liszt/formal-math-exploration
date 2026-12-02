# Recovering three prime factors from an unlabelled spectrum

Run T5, 2026-11-28. All symbols below are binary, all multiplicities are retained, and all primes displayed as different factors are distinct. The problem is Wasin So's Conjecture 7.3. The earlier two-prime proof supplies the odd-prime peeling method. The selected-row criterion below allows genuine collisions among base multiplicities. The binary-prime argument uses the parity character and the intersection of two adjacent slices. [So, §7](https://doi.org/10.1016/j.disc.2005.11.006) · [Earlier reconstruction, Theorems 1–2](NOTES.md)

## Results

1. For odd primes, spectral uniqueness holds at **every** order \(p^a q^b r^c\) with \(q>p^a\). There is no size restriction on \(r\). The exponents may all exceed one. In particular **every odd \(pq r^c\)** is covered, including when the powered prime is the smallest. These are standalone Lean results. The Lean inequality \(p^a<q-1\) is equivalent to \(p^a<q\) for the odd primes in this statement.
2. For \(2p^a r^c\) with \(p,r\) odd, it suffices that \(z\mapsto\sum_{i=0}^a\varphi(p^i)z_i\pmod r\) is injective on \(\{-1,0,1\}^{a+1}\). This includes **\(242\cdot31^c\) for every \(c\)**. Both the criterion and the example are formalized. On paper the same digit test also covers **\(p^a r^c s^d\) for every third odd prime \(s\)**. In particular it covers \(121\cdot31^c s^d\) for all odd \(s\notin\{11,31\}\).
3. For an odd base \(m\), let \(w_t=\varphi(t)\) for **all** \(t\mid m\). For \(n=2^c m\), \(c\ge1\), put \(B=2^{\max(c-2,0)}\). It suffices that \(\sum_t w_t z_t\) distinguishes vectors in \(\{0,\ldots,B\}^{\tau(m)}\). At \(c=2\) this is ordinary distinct subset sums, which gives **\(4pq\) for every two distinct odd primes**. The order-\(4pq\) case is also proved in Lean. The general binary lift is a paper proof.
4. A selected-row criterion, given below, applies to an arbitrary base on paper and to any two-prime-power base in Lean. The base spectral uniqueness theorem alone does not provide its hypotheses. An order-120 obstruction shows that even several exact distinguished eigenvalues together with the whole first folded histogram can lose the first layer.

## Selected rows and an odd peeling prime

Work first at \(n=mr^c\), \(r\nmid m\). Use additive orders for shells. The symbol has slices \(f_j(t)\), \(t\mid m\), according as the shell of order \(tr^j\) occurs, with \(f_0(1)=0\) and \(f_{c+1}=0\). The usual divisor set consists of the corresponding \(n/(tr^j)\). Use character **orders** \(s\mid m\) for rows, giving weight \(w_s=\varphi(s)\), and write \(M_{st}=c_t(m/s)\). The trivial character is \(s=1\). The unnormalised Fourier transform of the function constant with value \(u_t\) on order \(t\) is the function with values \(Mu\). Fourier inversion gives \(M^2=mI\), since all these functions are even.

For the second factor, write \(h\) for the valuation of the frequency, truncated to \(c\). Its row vector and its multiplicity at each base character are
\[
 E_h=\sum_{j=0}^h r^j M(f_j-f_{j+1}),\qquad \varphi(r^{c-h}).
\]
Indeed the order-\(r^j\) character sum at valuation \(h\) is \(\varphi(r^j)\) for \(j\le h\), \(-r^h\) for \(j=h+1\), and zero otherwise. Multiplicativity gives the formula including \(h=c\). The maximum eigenvalue is \(K=E_c(1)\). The trivial character sums the connection indicator and every other character sum has absolute value at most this degree.

After removing one copy of the trivial row, call a row *identifiable from bin counts* if any two subsets of the nontrivial rows with the same total weight agree on its membership. Always include the trivial row separately. Write \(I\) for any subset of the resulting rows. The strengthened invariant is injectivity of
\[
  u\longmapsto ((Mu)_s\bmod r)_{s\in I},
  \qquad u\in\{-1,0,1\}^{\tau(m)}.
\]
These are tests on the base weights and the restricted matrix. They do not quantify over symbols at the new order or assume its spectral uniqueness.

Suppose the exact layers through \(h-1\) have been reconstructed and subtracted, starting with \(E_{-1}=0\). Fold the remaining eigenvalues by residue modulo \(r^{h+1}\). Every surviving row over \(s\) has residue \(E_h(s)\), and its combined multiplicity is \(r^{c-h}w_s\). Divide the bin counts by \(r^{c-h}\) and remove one copy at \(K\bmod r^{h+1}\). Each bin now identifies membership of every nontrivial row in \(I\). Restore the known trivial residue when needed. Subtract the known \(E_{h-1}(s)\) and divide by \(r^h\) on those rows. The resulting entries give the restricted transform of the signed difference \(f_h-f_{h+1}\) modulo \(r\). Injectivity on ternary vectors recovers the difference exactly, hence the entire \(E_h\), including the rows that had lost their labels. Subtract its exact histogram and continue. Backward summation from \(f_{c+1}=0\) recovers the bits. In particular **unlabelled spectra of individual binary slices are never assumed available**.

If all nontrivial base weights have distinct subset sums, all rows survive. For odd \(r\) the invariant follows from \(M^2=mI\) and the three distinct residues of \(-1,0,1\). Lean proves modular inversion for a two-factor base by taking consecutive prime-power row differences along each axis.

### Three odd primes

For \(m=p^a q^b\) with \(p\) odd, the weights of **all** the \(p\)-classes have distinct subset sums. In increasing order the first is 1; each subsequent weight \(p^{i-1}(p-1)\) exceeds the sum \(p^{i-1}\) of its predecessors. If \(q-1>p^a\), a subset sum on the product has the form
\[
 A_0+(q-1)(A_1+q A_2+\cdots+q^{b-1}A_b),\qquad 0\le A_j\le p^a .
\]
Reduction modulo \(q-1\), then repeated reduction modulo \(q\), identifies every \(A_j\). These identify their subsets of \(p\)-classes. Apply the all-rows result to the third, odd prime. For two odd base primes to the first power, order them as \(p<q\); automatically \(q-1>p\).

### Two visible rows at an even base

For \(m=2p^a\), the trivial and order-two characters each have weight one. All other weights are multiples of \(p-1\), with equal weights for orders \(p^i\) and \(2p^i\). After removing the trivial entry, reduction of each bin count modulo \(p-1\) identifies the order-two row. On a signed digit \(u\), the two row values are \(U+V\) and \(U-V\), where \(U,V\) are the sums weighted by \(\varphi(p^i)\) on shells with respective 2-component order 1 and 2. Since \(r\) is odd, both scalars are recovered modulo \(r\). The stated ternary digit test recovers both vectors. At \((p,a,r)=(11,2,31)\), a difference satisfies \(x+10y+110z\equiv0\pmod{31}\), with each variable between \(-2\) and 2. Testing the 25 pairs \((y,z)\) leaves only \(x=y=z=0\), also checked in the kernel.

Here is the additional odd-prime corollary. Under the same digit test, all weights of \(p^a r^c\) have distinct binary subset sums. Indeed, suppose two such sums agree, and let \(d_j\in\{-1,0,1\}^{a+1}\) denote the difference between the two indicator vectors at exponent \(j\) of \(r\). With \(w_i=\varphi(p^i)\) and \(d_{c+1}=0\), the equality is
\[
 0=\sum_{j=0}^c r^j w\cdot(d_j-d_{j+1}).
\]
Modulo \(r\) the digit test gives \(d_0=d_1\). The first summand vanishes **over the integers**, so divide by \(r\) and repeat. All \(d_j=0\). Thus this base supports peeling every further odd prime. This also explains why the even specialization can alternatively be proved from its two exact singleton-class eigenvalues.

More generally, the same selected-row argument works on paper with base \(u^e p^a\) in place of \(2p^a\) whenever \(u^e\le p-1\). Every base row with nontrivial \(p\)-character has weight divisible by \(p-1\). Subtract the trivial character at its known residue; the remaining rows with trivial \(p\)-character have total weight \(u^e-1<p-1\). Reducing counts modulo \(p-1\) therefore gives their exact bin counts. Their individual weights \(\varphi(u),\ldots,\varphi(u^e)\) have distinct subset sums even for \(u=2\). Together with the anchor this labels the entire \(u^e\) axis. On this axis the observed transform is \(M_{u^e}\) applied to the vector of signed \(p^a\)-weighted sums, one for each shell on \(u^e\). Invert \(M_{u^e}\) modulo \(r\) and apply the digit test to each sum. For example this proves \(2^e 11^2 31^c\) for \(1\le e\le3\), including both \(484\cdot31^c\) and \(968\cdot31^c\). Only the \(e=1\) specialization has a dedicated Lean theorem.

## The binary peeling prime

Let \(m\) be odd. At order \(2^c m\), the only singleton character classes have orders 1 and 2. Every other character pairs with its inverse. After one copy of the degree \(K\) is removed, precisely one eigenvalue has odd multiplicity. It is the order-two value \(J\), even if originally \(J=K\).

For \(c=1\), the numbers \((K+J)/2\) and \((K-J)/2\) are the base-weighted sums of \(f_0\) and \(f_1\). Distinct binary subset sums recover them. Now let \(c\ge2\). Put
\[
 g=\sum_{j<c}\varphi(2^j) f_j,\qquad L=2^{c-1}.
\]
The top two base vectors are \(Mg-LMf_c\) and \(Mg+LMf_c\), each with second-factor multiplicity one. Consequently \((K-J)/(2L)=w\cdot f_c\) determines \(f_c\), and \((K+J)/2=w\cdot g\).

All layers over base row \(s\) have the same residue modulo two, namely \((M(f_0-f_1))_s\). Divide the parity-bin counts by \(2^c\). Binary subset sums label these parities, and \(M^2=mI\) with \(m\) odd recovers each bit of \(x=f_0\mathbin{\mathrm{XOR}}f_1\). Coefficientwise \(g\equiv x\pmod2\) and \(0\le g\le L\), so \(g=x+2u\) with \(0\le u_t\le2^{c-2}\). The known integer \((w\cdot g-w\cdot x)/2\) identifies \(u\) by hypothesis, hence \(g\) exactly. When \(c=2\), \(u\) is simply the indicator of the intersection of the first two slices.

Both top vectors are now known with all base labels. Remove their histograms, add twice the histogram of \(Mg\), and halve each resulting multiplicity. This is the ordinary spectrum at \(2^{c-1}m\) with the top slice deleted: lower valuation classes had twice their multiplicities at the smaller order and unchanged values, while the new terminal vector is \(Mg\). The weight hypothesis remains valid at the smaller exponent. Induction recovers all slices. This proof tolerates disconnected symbols and all eigenvalue coincidences. For \(4pq\) the four weights \(1,p-1,q-1,(p-1)(q-1)\) have distinct binary subset sums by the odd-base argument above.

## Where the unconditional induction fails

At \(120=24\cdot5\) take the two sets of **proper divisors**
\[
 D=\{3,5,8,30\},\qquad F=\{3,5,6,20\}.
\]
Both have degree 34, order-two eigenvalue \(-14\), and order-five eigenvalue 4. Their ordinary spectra folded modulo five give counts \((10,65,0,20,25)\) at residues \(0,1,2,3,4\). Nevertheless their first exact layers, listed by increasing character order \(1,2,3,4,6,8,12,24\) on the base, are respectively
\[
 (4,-4,-5,-4,11,-2,-1,1),\qquad (4,-4,-11,4,5,-2,1,1).
\]
In particular even their **labelled residues** disagree. The base order 24 is covered by the earlier two-prime theorem. This refutes recovery of the first layer from the proposed folded histogram, even supplemented by all three named exact eigenvalues. The graphs have different full spectra; for example 10 occurs only for \(D\).

The same obstruction can occur after arbitrarily many successfully identified layers. Pull back each connection set through the cyclic quotient from order \(120\cdot5^t\) to 120. Characters factoring through the quotient give \(5^t\) times the old eigenvalues by summing over a fibre; all other characters give zero by orthogonality. The first \(t\) valuation layers are therefore identically zero. The next folded counts modulo \(5^{t+1}\), even after removal of those layers, agree, and its two labelled layers are \(5^t\) times the displayed distinct vectors. This obstruction concerns the stated induction data. No pair here refutes So's conjecture.
