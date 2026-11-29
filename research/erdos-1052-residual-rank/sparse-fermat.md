# A Fermat divisor is forced among additional repeated primes

Write \(a=v_2(n)\) for a unitary perfect number. Fix a repeated odd prime \(p\) outside

\[
\{3,5,11,17,19,23,41,53,257\}.
\]

Let \(L\) be the set of all other repeated odd primes. If \(\sum_{q\in L}1/q\le10^{-35}\), then 5 is a simple prime factor of \(n\), supplies the only copy of 3, and is absent from \(2^a+1\). In particular \(4\mid a\). Moreover some \(q\in L\) satisfies

\[
q\equiv2\pmod3,\qquad q\mid 2^{2^k}+1,\qquad k=v_2(a).
\]

Thus even arbitrarily many additional repeated primes of sufficiently small reciprocal sum must include a divisor of this specific Fermat number. Their exponents are unrestricted. In the case of exactly two repeated odd primes, if the larger one is at least \(10^{35}\) and has a multiplicative order of 2 with an odd factor, the smaller one must belong to the nine-base list. The same conclusion holds whenever the larger prime is 3 modulo 4. [Nine-base proof](unique-repeat.md) [Exact enlarged-interval replay](unique_repeat.py)

**Proof.** Put \(h=10^{-35}\). Every extra repeated prime is at least \(1/h\). In the [single-base forest](variable_core.py) the original repeated base may spend arbitrary powers \(p^j\). The ordinary supplier, when present and unpaid, has at most one available label \(s\). Separate the leaf paths involving an extra prime. Their starts satisfy \(x+1=2^u p^j w d\) with \(w\in\{1,s\}\) and \(d>1\) supported on \(L\). If the supplier has been paid or is absent, use only \(w=1\). Summing the path losses \(2/(x+1)\) over all these choices bounds their total by

\[
2\frac p{p-1}\left(1+\frac1s\right)\frac h{1-h}.
\]

This uses the product inequality \(\prod_{q\in L}(1-1/q)^{-1}\le1/(1-h)\). The additional repeated components themselves have abundance at most \(1/(1-h)\). Together the two corrections are at most \(1/(1-4h)\), since \(p\ge7\) and every ordinary supplier is at least 5. All small cutoffs are below \(10^{35}-2\). A new label at an existing root puts its parent above the unseen-child boundary, as in the one-base proof. For the large-supplier test, count paths that spend both \(s\) and an extra prime in the extra-prime bound. The remaining paths spending \(s\) have the original bound. The replay includes the factor \(1/(1-4h)\) in every upper interval, including the ceiling for large suppliers.

At bases below 1,000 this eliminates no 3, a binary or repeated-component supplier of 3, and every ordinary supplier except 5 and 11 in the same range of binary exponents as before. The 11 test closes for each base outside the list. If 5 is in the seed, the paid-supplier checks eliminate every base outside the list, including 83 and 97 with their forced small factors. All ordinary demands in these tests are below the minimum extra repeated prime.

For the two bases 7 and 13, the same large-supplier and unpaid-supplier covers close at \(a\ge40\). The paid cases close for every \(a\ge10\) by the bounds in the nine-base proof. At smaller binary exponents no extra repeated prime can divide the Fermat number. The small-budget test at 13 and binary exponent 6 is valid with extra components because each extra base exceeds 19.

At larger bases the [shared-prime reciprocal bound](shared-prime-bound.md) implies \(p<10^{11}\), because \(1/(10^{11}+1)+h<10^{-11}\). There is no prime at \(10^{11}\). The shared sum is at most \(1/1009+h<1/1000\), so the [supplier argument](suppliers.md) forces an ordinary 5 or 11 outside the binary seed for \(a\ge10\). The supplier-11 cover already ends at a small cutoff, uniformly in \(p\ge1000\). To see this also treat every positive power of \(p\) as a new label. Its extra correction is at most \((1+1000^{-2})/(1-24/(11\cdot999))\), since the ordinary supplier has label budget 11. The replay verifies the resulting bound through cutoff 251, including the factor for \(L\).

Whenever the ordinary supplier is absent from the seed, \(a\) is even. At least one factor of the corresponding Fermat number is 2 modulo 3. If all such prime factors are \(p\), the exact modular sieve and forest certificates of the single-base proof apply. The three distinct factors at Fermat index 12 still give an immediate contradiction. The seed 641 case and the low exponents at 65,537 only force ordinary primes far smaller than \(10^{35}\). Thus the surviving case has an additional repeated prime of that residue dividing the Fermat number. The absence of 5 from the even binary seed gives \(4\mid a\).

For the small binary exponents previously checked by direct factorization, \(2^a+1<10^{35}\) and its simple descendants are smaller still. The budget argument at \(a<100\) counts at most one remaining component per remaining binary valuation. An additional repeated component has base at least \(10^{35}\), exceeding all the eligible primes used to bound the first available abundances. The upper bound therefore continues to cover all such components. The case \(a<10\) for a large base again closes by the isolated binary tree. Finally every prime factor of \(2^{2^k}+1\) has multiplicative order of 2 equal to \(2^{k+1}\) and is 1 modulo 4 when \(k\ge1\).
