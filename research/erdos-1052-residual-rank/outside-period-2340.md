# A common outside period through 2,340

For a unitary perfect number $n$, write $a=v_2(n)$ and $S=2^a+1$. Take the least common multiple $L$ of the base-two multiplicative orders of all odd prime divisors of $n$ outside $S$. Set $L=1$ for an empty set. The checker below tests the statement that for $L\le2340$ the complete list consists of the five known numbers. Their periods are respectively 1, 2, 4, 6 and 2,340. The exponent $a$, the remaining prime divisors of $n$, and their multiplicities have no imposed bounds.

## Covering all candidate periods

Every $L\le2340$ divides some integer $d$ between 1,171 and 2,340, for example the greatest multiple of $L$ at most 2,340. For such a $d$, the outside primes belong to the prime divisors of $M=2^d-1$. The [binary weight bound](outside-order-budget.md) gives $\sum_{p\mid M}v_2(p+1)\le d$. Together with [the half-weight inequality](outside-support-census.md) this implies $a\le2d$ for $a\ge6$. One direct proof of the weight bound compares $2^{v_2(p+1)}$ with $p$. It can exceed $p$ only at $p=2^w-1$. The product of all exceptional ratios is less than two, since the sum of $2^{-w}$ over a finite set of distinct $w\ge2$ is less than $1/2$. Thus $2^{\sum v_2(p+1)}<2M<2^{d+1}$.

For 797 of the 1,170 periods an upper bound for abundancy decides every exponent from 16 through $2d$ independently of the factorization of the large part of $M$. The cases below 16 and the exponents 17, 19, 21 and 23 are already classified. [Small exponent proof](small-binary-exponents.md) · [Exponent 23](binary-exponent-23.md)

At each candidate $(a,d)$ take all odd prime divisors of $M$ or $S$ up to 100,000 by an exact sieve and gcd product tree. For a small prime dividing $S$ to exponent $e$, the forced exponent in $n$ is at least $e$, so its maximum gain is $1+p^{-e}$. Every remaining small prime dividing $M$ can contribute at most $1+1/p$. After removing these small primes with multiplicity let $R$ be the product of the two remaining cofactors. Every other possible prime divides $R$ and exceeds 100,000. Thus their number is at most $\lfloor\log_2(R)/16\rfloor$ and each gain is at most $100002/100001$. The code compares the product of these upper gains and the binary gain with two using integers. A row with any unexcluded exponent fails this branch of the test. [Exact mass calculation](period_mass_bound.py)

For the other 373 periods, the supplied factors multiply to the corresponding $M$ and PARI/GP certifies all 4,866 distinct primes in these rows. For such a fixed menu the half-weight bound gives a maximum binary exponent of 350. The complete valuation-domain calculation enumerates every solution at every candidate exponent, checking prime-power successors and binary and odd prime balances. The checker compares each individual period against the subset of known solutions whose period divides it. For the fifth number the outside primes have orders 2, 3, 10, 18, 39, 52 and 156, of least common multiple 2,340. [Finite-support proof and enumeration](outside-support-census.md)

Run with assertions enabled. Full completion is reported on the line beginning `Completed periods through 2340` after both the partial-factor test and every exact period comparison have passed. All factor hints are included, with no network input to the computation. [Checker](common_outside_period_census.py) · [Period data](outside-period-2340.json)

~~~sh
python3 common_outside_period_census.py 2340 --periods outside-period-2340.json --gp gp
~~~
