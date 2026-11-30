# Three exceptions in the dyadic tower

If at most three odd prime divisors of a unitary perfect number have multiplicative order of 2 other than a power of two, then the number is **6, 60, 90 or 87,360**. All four qualify. The argument places no bound on the orders or the number of remaining prime factors. Together with the [classification for prime bases at least five](three-exception-period.md), this leaves base 3 in the three-exception question.

Use $F(x)=1+1/x$ and $R(a)=2^{a+1}/(2^a+1)$. Any further candidate has the primes 3, 5 and 7 all simple and has even $a=v_2(n)\ge12$. Every odd prime congruent to 2 modulo 3 apart from 5 is absent or has even exponent. The odd product is thus at least $R(12)=8192/4097$ and strictly below 2. [Simple-core proof](small-base-three.md)

## The two remaining exceptions are small

The prime 7 uses one exception. The smallest possible further exceptional component is 13, since 11 cannot be simple. The dyadic tower's product is less than
$$
 V=1.712810\prod_{p\in\{17,257,641,65537\}} F(p^2)/F(p).
$$
The exact inequality $VF(7)F(13)F(160)<R(12)$ forces exactly two more exceptional prime powers $x,y$, both strictly below 160. [Uniform tower bound](one-exception-period.md)

## Bounding all dyadic primes beyond 3, 5 and 17

For every finite set of the other dyadic primes present in $n$, the sum of $1/p^{v_p(n)}$ is less than $1/10000$. To verify this for order $2^s$ with $1\le s\le20$, put $m=2^s$ and $H=2^{14}m$. Every such prime $p$ is 1 modulo $m$ and divides $2^{m/2}+1$. Test the integers $p=1+km<H$ for the congruence $2^{m/2}\equiv-1\pmod p$ and primality by trial division. For each qualifying $p$ outside 3, 5 and 17, charge $1/p^2$ when $p\equiv2\pmod3$ and $1/p$ otherwise. All remaining primes of this level are at least $H$. Their product divides $2^{m/2}+1<2^{m/2+1}$, so their reciprocal mass is at most $(m/2+1)/(H(s+14))$.

For $s\ge21$ the order-layer harmonic estimate gives $(s+1)/2^s$. This comes from the bound of $2^s$ on the number of distinct primes dividing $2^{2^s}-1$ and the spacing of the primes in the progression $1\pmod{2^s}$. Their harmonic sum is at most $H_{2^s}/2^s\le(s+1)/2^s$. Summing all these levels gives $23/2^{20}$. Adding the three rational estimates gives less than $1/10000$. The corresponding abundancy product is bounded by $10000/9999$. [Exact verifier](dyadic_three.py)

## Separating all possible products

Enumerate odd prime powers $x,y<160$ of different bases outside the tower and the simple core. For an odd prime below 160, membership in the dyadic tower is equivalent to $2^{256}\equiv1\pmod p$, because its order is at most $p-1$. Discard odd exponents at bases congruent to 2 modulo 3. Write $L=F(3)F(5)F(7)F(x)F(y)$. If 17 has exponent two, the product belongs to the closed interval with endpoints $LF(17^2)$ and $LF(17^2)10000/9999$. If 17 is absent or has higher even exponent, the endpoints are $L$ and $LF(17^4)10000/9999$. Each of the 272 intervals has lower endpoint at least 2 or upper endpoint below $8192/4097$. This contradicts the required odd product.

The exact arithmetic and the primality tests run with the Python standard library. The result is a written proof with a computation certificate. The [Lean-verified uniform bound](PrimePowerPeriodMass.lean) supplies one input to the argument.
