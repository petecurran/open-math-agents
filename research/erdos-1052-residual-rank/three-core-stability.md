# Additional repeated primes at three prescribed cores

Let \(n\) be unitary perfect. Prescribe the exact odd components at the bases of one of
\[
c=3^7,\quad 3^7\,11^2,\quad 3^5\,181^2.
\]
Let \(L\) contain all *other* odd prime bases with exponent at least two. Suppose \(\sum_{p\in L}1/p\le2^{-110}\). Write \(a=v_2(n)\), \(k=v_2(a)\) and \(F_k=2^{2^k}+1\). Then

* \(2^{14}\mid a\). The 35 positive indices in the replay are all excluded values of \(k\), including every integer from 1 through 13.
* Every prime \(q\equiv2\bmod 3\) dividing \(2^a+1\) belongs to \(L\). At least one such prime divides \(F_k\), has multiplicative order \(2^{k+1}\) for the base 2, and occurs in \(n\) to an even exponent.
* Every member of \(L\) congruent to 2 modulo 3 has even exponent in \(n\). Every simple odd prime \(z\equiv2\bmod3\) in \(n\) is smaller than \(2^{103}\).

The number of additional repeated primes is unrestricted. With exactly one extra repeated base \(q\ge2^{110}\), these conclusions force \(q\equiv2\bmod3\), \(q\mid F_k\), and an even exponent at \(q\). For a variable nonempty \(L\), the divisor of \(F_k\) also gives \(\min L\le 2^{2^k}+1\). [Exact arithmetic and modular witnesses](three_core_stability.py)

## Small binary exponents

For \(1\le a\le100\), each prime divisor of the binary increment and of a prescribed component increment lies below \(2^{110}\). The same holds at every subsequent simple prime increment because its odd prime factors decrease. Each required prime outside the prescribed bases must therefore be simple. Start by charging the prime valuations in \(2^a+1\), then charge the odd part of every prescribed or newly forced simple component increment. Two demands for a simple prime, or more demands for a prescribed prime than its exponent, contradict \(\sigma^*(n)=2n\). In addition, the valuations at 2 of all odd component increments sum to exactly \(a+1\). A forced subtotal already above \(a+1\) is impossible. These tests close all 300 pairs. The same implementation retains the known solutions at \((c,a)=(9,1),(625,18)\). [Seed certificates and replay](three_core_stability.py)

## The interval margin

At \(a\ge101\) prolong the [three fixed-core interval proofs](core-2187.md). Set \(h=2^{-110}\), \(\sigma_{-1}(c)=\sum_{d\mid c}1/d\), and \(G=[1-(1+2\sigma_{-1}(c))h]^{-1}\). The extra repeated components and all additional hidden leaf paths using their bases cost at most the factor \(G\) in the [perturbation argument](sparse-core-tail.md). Every cutoff in the three certificates is at most \(576460752303423488000<2^{110}-2\). The enumerated small forests are unchanged. A first hidden parent of a visible root \(r\) whose increment contains an extra base already satisfies \(y+1\ge2r(K+1)\) at cutoff \(K\), as required by the refined parent estimate. The sharper path recurrence only tests the primality of possible successive vertices, so also applies to these paths. The exact comparisons for each \(c\) give
\[
(1+2^{-101})\,G\,\frac{2^{103}+1}{2^{103}-1}<1+2^{-100}.
\]
All the binary and perturbation costs consequently fit within the upper endpoints of the published certificates. Their lower endpoints use only retained odd components.

For odd \(a\) the binary increment spends one copy of 3. For \(v_2(a)=1,2,3\) it supplies the simple prime 5, 17, or 257. The corresponding four interval exclusions apply. If a member \(q\in L\), \(q\equiv2\bmod3\), had odd exponent \(e\), its increment \(q^e+1\) would spend one copy of 3. The odd-exponent certificate uses only that expenditure, so applies regardless of the parity of \(a\). Thus every such \(e\) is even.

For \(16\mid a\), every prime \(z\equiv2\bmod3\) dividing \(2^a+1\) has \(v_2(\operatorname{ord}_z(2))=k+1\ge5\). It cannot be the prescribed prime 11 since 2 has order 10 modulo 11. The other prescribed primes are 3 and 181. If \(z\) were simple, it would already have its unique supplier in the binary increment and would spend one copy of 3. The published multiple-of-16 exclusion applies with the same margin \(G\). Therefore every such \(z\) belongs to \(L\). Since \(F_k\equiv2\bmod3\) divides \(2^a+1\), at least one such \(z\) divides \(F_k\). Its order is then exactly \(2^{k+1}\).

For every listed index the replay gives \(d<2^{110}\) coprime to \(c\), with \(d\equiv2\bmod3\) and \(2^{2^k}\equiv-1\bmod d\). At least one prime \(z\equiv2\bmod3\) divides \(d\), contradicting the lower bound for the bases in \(L\). The elementary modular checks suffice even for a composite witness. The divisors were taken from the FermatSearch records. [Factor records](https://www.fermatsearch.org/factors/faclist.php)

Finally suppose an ordinary simple prime \(z\equiv2\bmod3\) is at least \(2^{103}\). It lies outside the small forced trees. Remove \(z\) and its successive simple suppliers as long as they exist. A simple prime has a unique supplier, and each simple supplier is at least twice the previous prime minus one. The entire deleted path has abundance at most \((z+1)/(z-1)\). Every retained ordinary vertex keeps all of its ordinary children, since a supplier of a deleted vertex would itself have been deleted. The shift of \(z\) spends a copy of 3 unavailable to the retained components. The one-copy certificate therefore bounds the rest of the forest, and the displayed interval margin pays for the whole deleted path. This excludes every such \(z\). The argument gives necessary conditions for solutions in the stated family. The finiteness question for unrestricted cores remains open.
