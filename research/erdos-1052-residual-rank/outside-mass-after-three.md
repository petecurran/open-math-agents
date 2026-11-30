# An unconditional bound after deleting any three odd primes

Let $n$ be any unitary perfect number other than $6,60,90,87360$. Let $b$ be any prime, and let $E$ be any set of at most three odd primes. Define $T$ to consist of the odd prime divisors of $n$ outside $E$ whose multiplicative order of 2 divides no $2b^t$. Then
$$
  \sum_{p\in T}\frac1p>\frac1{100000}.
$$
For the dyadic tower $b=2$ there is a stronger bound using the full prime powers,
$$
  \sum_{p\in T}\frac1{p^{v_p(n)}}>\frac1{4000}.
$$
The number of primes in $T$ is unrestricted. In particular, writing $a=v_2(n)$, at least four distinct odd prime divisors outside each tower are smaller than $100000(a-2)$. Indeed the odd components supply at least one factor of 2 each to $2n$, hence there are at most $a+1$ of them. Remove the three smallest outside primes and bound the remaining sum by their count divided by the fourth. The [exact three-exception theorem](ternary-three.md) ensures four such primes exist in the first place. When $a=b^h$ is a prime power, applying the result with that base gives four prime divisors outside $2^a+1$. At $b=2$, removing the three smallest outside components by size gives four such components each strictly below $4000(a-2)$.

This is a written proof with an exact arithmetic verifier. The universal tower abundancy estimates used as inputs were also checked in Lean. [Full verifier](outside_mass_after_three.py) · [Independent checks for all odd bases](outside_mass_crosscheck.py) · [Dyadic verifier](dyadic_mass_after_three.py) · [Lean input](PrimePowerPeriodMass.lean)

## How the small omitted mass enters the proof

Enlarge $E$ if necessary to include exactly three outside prime divisors. Suppose the claimed lower bound fails. Write $F(z)=1+1/z$ and $R(a)=2^{a+1}/(2^a+1)$. When the omitted reciprocal sum is at most $1/L$, the omitted abundancy product is at most $L/(L-1)$. This follows from $(1-\sum u_i)\prod(1+u_i)\le1$ for nonnegative $u_i$. Use $L=4000$ at $b=2$ and $L=100000$ at the other bases. At the latter bases every omitted prime is also at least $L$. Thus prime factors below $L$ detected in the shifted components must actually be supplied by the retained bases.

The strict abundance comparisons that forced simple 3, 5 and 7 in the [three-exception](three-exception-period.md) and [small-base](small-base-three.md) arguments survive multiplication by $L/(L-1)$. The dyadic argument orders the retained exceptions by component size. If a simple 7 exists in that case, its reciprocal $1/7$ is too large to be omitted. At the other bases a mandatory small outside prime belongs to $E$ because its base is below $L$. The verifier checks the modified rational comparisons.

One step at $b=3$ needs a new argument because a large omitted prime could divide a large seed. Suppose the component at 5 is repeated. The strict bounds force the three retained exceptions to be $25,11,13$, with 11 and 13 simple. The tower prime 73 cannot be simple, because $73+1$ would require the outside prime 37, which is below $L$ and absent from those exceptions. Consequently the odd abundance is less than
$$
 \frac{L}{L-1}U_3 F(25)F(11)F(13)\frac{F(73^2)}{F(73)}<R(8).
$$
The even exponent must then be 6. Its seed and $25+1$ both supply 13, contrary to simplicity. This forces 5 simple at $b=3$ as well. Once 3, 5 and 7 are simple, the binary exponent is even and all other odd primes congruent to 2 modulo 3 have even exponent when present. The exclusions for $a=6,8,10$ in the simple-core proof use only the full unitary product and hold regardless of the omitted set. We may therefore assume $a\ge12$.

## Dyadic tower

Allow the omitted product factor $4000/3999$ in the [dyadic proof](dyadic-three.md). The retained exceptions besides 7 now have components $x,y<200$ since $VF(7)F(13)F(200)\,4000/3999<R(12)$. The reciprocal sum of the dyadic primes beyond 3, 5, 17 still costs less than $1/10000$ when charged at their compulsory exponents. Enumerating the enlarged set of pairs and the two possibilities for 17 gives 460 intervals. All their lower endpoints are at least 2 or their upper endpoints, including both tail factors, are below $R(12)$. Lean independently checks the complete list of permitted exceptional components and every one of these rational interval comparisons. [Lean interval certificate](DyadicThreeIntervals.lean)

## Base 3

Use the six retained head primes, their 192 exponent rows and the 20 possibilities for $x<220$ in the [base-three certificate](ternary-three.md). Multiply the upper bound $H$ in each row by the extra $100000/99999$. Every explicitly charged shift in these rows is below $100000$. If $a=12$, all factors of $4097=2^{12}+1$ are also below that threshold. The same finite seed and divisibility checks exclude the rows at 12.

For even $a\ge14$ the proof uses no assumption on the prime factors of the seed. Let $L_0,H$ be the lower and upper bounds including $F(x)$ before accounting for the other retained exception $y$. After the preliminary abundance and divisibility checks, any row with $HF(x)\ge R(14)$ satisfies $H<R(14)$. Therefore
$$
 y\le H/(R(14)-H).
$$
The largest integer upper bound is 23,746, so all factors of $y+1$ are below 100,000 as well. Enumerate every allowed prime power $x\le y$ through the rational bound. Exactly two candidates survive the abundance intervals and the tests on earlier shifts. One has $x=31,y=157$ and would require the outside prime 79 from $157+1$. The other has $x=13,y=67$ and would require 17 from $67+1$. Neither prime can be supplied by its row. This eliminates every exponent at least 14.

## Prime bases at least five

The retained exceptions include 5 and 7. The upper tower bound after forcing the core is $1.401$. Since $1.401F(5)F(7)F(25)100000/99999<R(12)$, the third retained component is below 25. It is either 13 or 19 because all other available bases below 25 are congruent to 2 modulo 3 and require even exponent.

For $b\ge512$, the reciprocal sum of every positive tower level together is at most $1/511+9\cdot512/(2\cdot511^2)$. This follows by summing the harmonic estimate at steps at least $2\cdot512^j$. Adding the base prime 3 and the three exceptional components falls below $R(12)$ even with the omitted factor. For $5\le b<512$, enumerate head primes below 1000 and retain exact allowable powers through 10,000. Bound larger powers at each head prime by the first allowable omitted power. For the remaining prime bases use the finite head through $2^{17}$ and the tail calculation from the [uniform estimate](one-exception-period.md). At $b=5$ a sharper estimate tests the first seven levels through $8192\cdot 2b^j$ and uses the geometric harmonic bound on higher levels. It gives remaining reciprocal mass below $0.000922$. Each exact shifted component is below 100,000, so every outside prime it requires must belong to the three retained exceptions. After discarding unsupplied shifts, all 195 remaining intervals miss $[R(12),2)$. This finishes the proof.
