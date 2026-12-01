# A repeated prime at least 17 in the one-simple-prime case

Suppose there is a sixth unitary perfect number and take the smallest number outside the known five. Put $a=v_2(n)$ and $S=2^a+1$. **Either at least two distinct primes of $S$ occur exactly once in $n$, or some prime of $S$ at least 17 occurs at least twice in $n$.** If 17 is the largest such repeated prime and at most one simple prime of $S$ occurs, then $a=4p$ for an odd prime $p$, $17^2$ divides $n$, and $(2^{4p}+1)/17$ is itself a prime occurring once in $n$.

These statements allow arbitrarily many other repeated odd primes, with arbitrarily high exponents. They strengthen the [earlier threshold of five](primitive-seed-alternatives.md). More generally, call a solution primitive if it has no predecessor under either of the two single-prime binary contractions. These conclusions apply to every primitive solution outside the five. The least unknown solution is primitive because the only forward contraction inverse starting at a known number is the step from 6 to 60. [Elementary transfers and the known controls](primitive-seed-alternatives.md)

## Which exponents survive for a fixed set of repeated seed primes?

Let $P$ be a finite set of odd primes containing all primes dividing $S$ that occur at least squared in $n$. Assume at most one prime dividing $S$ occurs once in $n$. Every seed prime divides $n$, so after stripping all factors in $P$ the residual is 1 or a single simple prime. Write $a=hu$ with $h$ a power of two and $u$ odd. Define $J$ to consist of 6 together with the even multiplicative orders of 2 modulo the primes of $P$, and set $D=\max(J)/2$.

For each divisor $d$ of $u$, the Bang–Zsigmondy theorem at index $2hd$ supplies a prime of exact order $2hd$, except at index 6. At index 2 use the prime 3 directly. This prime divides $2^{hd}+1$ and hence $S$. Different indices supply different primes. Therefore at most one of the indices $2hd$ lies outside $J$. More generally, if $k$ simple seed primes are allowed, at most $k$ indices can lie outside $J$. Whenever $u$ has at least $k+1$ prime factors with multiplicity, remove its $k$ least prime factors to leave $s$ in the full exponent $a$. The $k+1$ nested indices starting at $2s$ imply $s\le D$, and $a\le D^{k+1}$ since $s$ contains an odd factor at least as large as every removed prime. This bound does not involve any exponent of a repeated prime in $n$. [Glasby, Lübeck, Niemeyer and Praeger on primitive prime divisors](https://research-repository.uwa.edu.au/files/21535004/Glasby_et_al_2017_PRIMITIVE_PRIME_DIVISORS_AND_THE_nTH_CYCLOTOMIC_POLYNOMIAL.pdf)

For $k=1$ the following enumeration covers all cases.

* Include every $a\le D$. If $u$ is composite, write $a=sp$ with $p$ the least odd prime factor of $u$. The nested indices give $s\le D$. Enumerate those $s$ with an odd factor and odd primes $p$ up to the least odd factor of $s$. Reject an exponent when at least two of its indices lie outside $J$.
* If $u=1$ and $a>D$, every prime of $2^a+1$ has order exactly $2a$. Thus none belongs to $P$, and $S$ must itself be a simple prime. Removing it and lowering $a$ by one gives a predecessor.
* Suppose $u=p$ is an odd prime and $a>D$. Put $F=2^h+1$ and $B=(2^{hp}+1)/F$. A prime of order $2a$ lies in $B$ outside $P$. Thus all primes in $F$ lie in $P$, so $h\le D$ by their order $2h$. Any prime $r\mid B$ either has order $2a$, or has order $2h$ and divides $F$. In the latter case substituting $2^h=-1\pmod r$ in the quotient gives $r=p$. If $p\mid F$, include the exceptional exponent $hp$ in the finite enumeration. Otherwise every prime of $B$ lies outside $P$, and $B$ must be a simple prime. At $h=1$ it gives a predecessor by lowering $a$ by two. At $h=2$ and $p\ge5$, the identity
  $2^{2p}+1=(2^p-2^{(p+1)/2}+1)(2^p+2^{(p+1)/2}+1)$
  has both factors greater than $F=5$, so the quotient cannot be prime. The small exponent $a=6$ is known. At $h\ge4$ only Fermat numbers $F$ entirely supported on $P$ can leave an unbounded family.

For each finite exponent, strip $P$ from $S$. A failed Fermat congruence certifies a composite residual. When the residual is a prime outside $P$ and the stripped part is 1 or 3, the indicated binary contraction applies, except that the very small exponents are already classified. The replay independently certifies the remaining prime residuals using PARI/GP. Passing the seed test is a necessary condition for an actual solution.

## Explicit consequences

For all primes through 13, $D=6$. The finite filter leaves $a=1,2,3,5,6,9,10,15$, and no Fermat number at $h\ge4$ is supported. With 17 included, the only extra finite exponent is 4, and the only remaining family has $h=4$, $F=17$. In that family the prime outside $P$ occupies the unique simple slot, so 17 is repeated. The [complete unrestricted census through exponent 15](small-binary-exponents.md) handles every finite exception in these two statements.

For all primes through 251 the only Fermat family is again $F=17$. If 17 is excluded from $P$, there is no such family. Combining the finite calculation with the existing exclusions through 15 and at 21, every primitive sixth solution with at most one simple seed prime, with no repeated seed prime above 251, and with 17 absent as a repeated seed prime must have

$$a\in\{18,25,26,27,29,30,41,49,53\}.$$

Thus this class contains only finitely many whole unitary perfect numbers by the site's fixed-exponent finiteness theorem. The result leaves the listed exponents open for this class. The fifth known number has three simple seed primes and is outside the hypothesis. [Exact enumeration and direct cross-check](seed_prime_orders.py) · [Fixed-exponent finiteness](https://lefttosolve.com/p/Erdos1052.erdos_1052)

Run `python3 seed_prime_orders.py --gp gp` with Python assertions enabled. The checker verifies the four finite sets of candidates, the Fermat families, primality of 16 possible residuals, and direct stripping at all 512 initial exponents for each allowed set.

The accompanying Lean file verifies the counting injection from distinct indices, the factor-size obstruction to a prime quotient, and the difference-of-squares identity used when $h=2$. The general primitive divisor theorem is an external input to the written proof. [Lean identities](SeedOrderRestrictions.lean)
