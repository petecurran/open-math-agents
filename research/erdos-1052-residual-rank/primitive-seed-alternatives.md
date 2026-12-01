# A necessary alternative for the least unknown unitary perfect number

If a sixth unitary perfect number exists, let $n$ be the least one outside the five known numbers and put $a=v_2(n)$. **Either at least two distinct primes dividing $2^a+1$ occur exactly once in $n$, or a prime $r\ge5$ dividing $2^a+1$ occurs at least twice in $n$.** The statement permits arbitrary size, prime multiplicities and binary exponent. In particular the search for a new primitive solution at any core $3^e$ can require at least two distinct simple seed primes, simultaneously for every $e$.

More precisely, whenever neither alternative holds, $n$ equals 6 or 90 or has a strictly smaller unitary perfect predecessor. The predecessor has the same repeated odd prime powers. This extends the complete finite census for composite odd parts of the binary exponent to a size-independent descent under the stated restriction on repeated seed primes. [Binary exchanges and the primitive reduction](binary-expansions.md) · [General allocation bound](seed-root-allocation.md)

Every prime factor of the binary seed $2^a+1$ divides $n$, with at least its seed valuation. This follows from the product identity for the unitary sum. An odd unitary perfect number is impossible: its unitary sum is a power of two times an odd number with valuation at least the number of distinct odd prime divisors. Equality to twice the number would allow at most one odd prime power, whose abundance is strictly less than two. Thus $a\ge1$.

For even $a$, the seed is coprime to 3. Under the two restrictions it must itself be a simple prime $q$. Removing $q$ and lowering the binary exponent by one preserves abundance, since
$$
       (1+2^{-a})(1+1/q)=1+2^{-(a-1)}.
$$
For odd $a$, at most one prime occurrence other than 3 is available in the entire seed. An odd composite $a$ other than 9 always requires at least **two** such occurrences. Here is an elementary proof.

If some prime $p\ge5$ divides the composite $a$, take $d=p$. Otherwise $a$ is a power of 3, and for $a\ge27$ take $d=9$. In both cases $d$ is a proper divisor of $a$ and $x+1=2^d+1$ has a prime factor other than 3. For $d=9$ it has factor 19. For $d=p$, the powers of 2 modulo 9 show the valuation at 3 is one, and $2^p+1>3$. Write $a=dt$ with $t\ge3$ odd. The quotient $(x^t+1)/(x+1)$ also has a prime factor other than 3. If $3$ does not divide $t$, the alternating geometric sum is $t$ modulo 3 and exceeds one. If $3\mid t$, the quotient is divisible by $x^2-x+1$. For $x=3j-1$ this factor equals $3(3j^2-3j+1)$, where the second factor exceeds one and is coprime to 3. These two nonternary occurrences belong to disjoint integer factors of the seed. A repeated occurrence of the same prime is equally impossible under the hypotheses.

This leaves odd $a=1,9$ or an odd prime. The complete low-exponent census gives 6 and 90 at $a=1$, and no solution at 3 or 9. At an odd prime $a\ge5$ the valuation at 3 is one, so $q=(2^a+1)/3$ must be a simple prime. Removing it and lowering $a$ by two again preserves abundance:
$$
       (1+2^{-a})(1+1/q)=1+2^{-(a-2)}.
$$
The possible forward moves from any of the five known numbers are checked directly by testing $q=2^{a+1}+1$ and $q=(2^{a+2}+1)/3$ for integrality, primality and coprimality to the parent. The only move is from 6 to 60. A smaller predecessor of a putative least unknown number therefore gives a contradiction. [Unrestricted low-exponent census](small-binary-exponents.md) · [Lean verification of the reverse identities](NearbyBinaryTransfers.lean) · [Exact replay](primitive_seed_alternatives.py)

## Divisor count for an arbitrary number of simple seed primes

Suppose the only repeated odd prime allowed to divide the binary seed is 3. Write $u$ for the odd part of $a$ and $k$ for the number of simple seed primes other than 3. Then for even $a$ we have $\tau(u)\le k$. For odd $a$ we have
$$
                    \tau(a)-1-\mathbf1_{3\mid a}\le k .
$$
Indeed, for $a=2^t u$ the seed is the product of $\Phi_{2^{t+1}d}(2)$ over $d\mid u$. Each factor is an integer greater than one: every primitive root of unity of order at least two lies at distance strictly greater than one from 2. For even $a$ there is no factor of 3 in the seed. For odd $d$, $v_3(2^d+1)=1+v_3(d)$, by the geometric sum and cubic identity above. Inverting the divisor sum of these valuations, or inducting on the divisors, shows that $\Phi_{2d}(2)$ contains one factor of 3 precisely at powers of 3 and none elsewhere. The only blocks with no other prime are $d=1,3$, with value 3. At $d=3^j$, $j\ge2$, the factor $x^2-x+1$ at $x=2^{3^{j-1}}$ exceeds 3. Every other block therefore needs its own nonternary simple prime. The independent arithmetic check tested all 1,000 odd indices through 1,999. [Cyclotomic polynomial identities](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf)
