# Three exceptional primes at every prime base of at least five

Let $b\ge5$ be prime. Write $P_b$ for the odd primes $p$ for which the multiplicative order of 2 modulo $p$ divides $2b^t$ for some $t\ge0$. If a unitary perfect number has at most three distinct odd prime divisors outside $P_b$, then it is **6, 60, 90 or 87,360**. All four work for every such $b$. In particular, any other unitary perfect number has at least four odd prime divisors outside each $P_b$.

The following is a written proof with an exact arithmetic certificate. The three-exception result here covers prime bases of at least five. The [two-exception theorem](two-exception-period.md) also covers bases 2 and 3. [Exact arithmetic certificate](three_exception_period.py)

## Bounding all primes in the tower

Use $F(x)=1+1/x$ and $R(a)=2^{a+1}/(2^a+1)$. If $a=v_2(n)$, the product of $F(p^{v_p(n)})$ over all odd prime divisors of a unitary perfect number equals $R(a)$. The event's small-exponent theorem leaves only 6, 60 and 90 when $a<5$. We may take $a\ge5$. [Upstream small-exponent theorem](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R2.lean#L527)

Every finite subset of $P_b$ has product of $F(p)$ strictly below $U_b$, with
$$
U_5=1.521005,\qquad U_{11}=1.42,\qquad U_b=1.39\quad(b\ne5,11).
$$
For $5\le b<128$ the certificate uses the largest $D=b^j<4096$. It finds every prime below $2^{17}$ dividing $2^{2D}-1$, verifies completeness by removing those factors and taking block gcds, and multiplies their factors $F(p)$. The unlisted reciprocal mass is at most $15/4096+2D/(17\cdot2^{17})$ by the layer estimate. For $b\ge128$ the $j$th positive layer, starting at $j=1$, has reciprocal mass bounded by $(2+7j)/(2\cdot128^j)$. The sum is $1/127+7\cdot128/(2\cdot127^2)$. Only 3 is present at level zero. These bounds give the displayed constants using $\prod(1+x_i)\le1/(1-\sum x_i)$ when $x_i\ge0$ and $\sum x_i<1$. [Layer estimate and product argument](one-exception-period.md)

Call a prime simple when its exponent in $n$ is one. If a known member $p$ of $P_b$ is absent or has exponent at least two, multiply the upper bound by $F(p^2)/F(p)$. To see this, first adjoin $p$ to the finite set used in the tower bound. Several such reductions multiply. Missing exceptional factors can be bounded by any factor $F(x)>1$.

## Forcing 3 and 5

The prime 3 belongs to every $P_b$. If 3 is absent or repeated, the total odd product is less than $1.521005[F(9)/F(3)]F(5)F(7)F(11)<R(5)$. Thus 3 is simple.

Suppose 5 is absent or repeated. For $b\ne5$, the three exceptional prime powers have factors with product at most $F(7)F(11)F(13)$, since $5^2>13$. Multiplying by $1.42$ gives less than $R(5)$.

For $b=5$, both 11 and 251 are in $P_5$. When 11 is absent or repeated, the upper bound is $U_5[F(121)/F(11)]F(7)F(13)F(17)<R(5)$. When 11 is simple, $11+1$ supplies the sole factor of 3 in $2n$. The seed $2^a+1$ is therefore indivisible by 3, so $a$ is even and at least 6. Neither 17 nor 251 can be simple because both shifted values are divisible by 9. With 5 still absent or repeated, the bound becomes $U_5[F(251^2)/F(251)]F(7)F(13)F(19)<R(6)$. This proves that 5 is simple in every case.

Now $5+1$ supplies the unique factor of 3. Again $a$ is even and at least 6. Every other odd prime congruent to 2 modulo 3 is absent or has even exponent. In particular the tower bound at $b=5$ drops to
$$
V_5=U_5\frac{F(121)}{F(11)}\frac{F(251^2)}{F(251)}<1.401.
$$
At $b=11$, the tower contains 23, so $U_{11}F(23^2)/F(23)<1.39$. At all remaining bases the original bound is already 1.39.

## Forcing 7 and 13

For all prime $b\ge5$, the primes 5 and 7 are outside $P_b$ because their orders are 4 and 3. If 7 is absent or repeated and $b\ne5$, the upper bound becomes $1.39F(5)F(11)F(13)<R(6)$. At $b=5$, the prime 11 belongs to the tower, giving $V_5 F(5)F(13)F(17)<R(6)$. Hence 7 is simple, using the second exception.

Every prime divisor of $2^a+1$ has order divisible by 4 when $a$ is even. Indeed its order divides $2a$ and does not divide $a$, so its 2-adic valuation is $v_2(a)+1$. Such a prime lies outside $P_b$ and differs from 7. The seed divides $n$, since it is odd and divides $2n$ by the unitary product identity. Thus it divides $5x$, where $x$ is the prime power belonging to the third exception. This exception exists because $2^a+1\ge65$.

If $a\ge8$, the seed inequality gives $x\ge52$, so the whole product is strictly less than $1.401F(5)F(7)F(52)<R(8)$. We must have $a=6$, whose seed is $65=5\cdot13$. The third exception is therefore based at 13. If its exponent is at least two, $1.401F(5)F(7)F(169)<R(6)$. Thus 13 is simple too.

The four simple factors already supply $F(3)F(5)F(7)F(13)=128/65=R(6)$. Any additional factor would exceed the required product. This gives $n=2^6\cdot3\cdot5\cdot7\cdot13=87{,}360$. Conversely this factorization verifies unitary perfection directly. Its three exceptions are 5, 7 and 13. Direct multiplication verifies the three smaller examples as well.
