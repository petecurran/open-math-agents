# Three exceptions at bases 2 and 3 force a simple core

Fix $b=2$ or $3$. Suppose at most three odd prime factors of a unitary perfect number $n$ have multiplicative order of 2 outside the divisors of all $2b^t$. Then either $n$ is one of $6,60,90,87360$, or
$$
 v_3(n)=v_5(n)=v_7(n)=1,\qquad a=v_2(n)\ge12,\qquad 2\mid a.
$$
In the latter case every odd prime $p\ne5$ with $p\equiv2\pmod3$ that divides $n$ has even exponent. The classification for three exceptional primes at these two bases remains open beyond these restrictions. [Three exceptions at prime bases at least five](three-exception-period.md) · [Exact inequalities](small_base_three.py)

Write $F(x)=1+1/x$ and $R(a)=2^{a+1}/(2^a+1)$. For $a\ge5$ the required odd product is at least $R(5)$. Write $U_2=1.712810$ and $U_3=1.650573$ for the strict upper bounds on tower abundance. Reducing the contribution of a known tower prime $p$ from $F(p)$ to $F(p^2)$ is valid whenever it is absent or repeated. [Uniform bounds and their proof](one-exception-period.md)

## Forcing 3, 5 and 7

If 3 is absent or repeated, even the three largest possible exceptional contributions fall short. The upper bounds are $U_2[F(9)/F(3)]F(7)F(11)F(13)$ and $U_3[F(9)/F(3)]F(5)F(11)F(13)$, both below $R(5)$. Hence 3 is simple and no shifted component is divisible by 9. In particular, 17 cannot be simple.

For $b=2$, if 5 is absent or repeated, the odd product is below $U_2[F(17^2)/F(17)][F(25)/F(5)]F(7)F(11)F(13)<R(5)$. Both 5 and 17 belong to this tower.

For $b=3$, suppose first that 5 is absent. Then the tower prime 19 cannot be simple because its shifted component would supply 5. We obtain $U_3[F(19^2)/F(19)]F(11)F(13)F(23)<R(5)$. Now suppose 5 is present with exponent at least two, using one exception. If 11 is absent or repeated, the bound is $U_3 F(25)F(13)F(23)<R(5)$. Thus 11 is simple and $11+1$ consumes the unique factor of 3. The seed is indivisible by 3, so $a$ is even and at least 6. The exponent of 5 is even. The third exceptional component must be 13 to the first power, since $U_3 F(25)F(11)F(23)<R(6)$ and 17 cannot be simple. Also $U_3 F(625)F(11)F(13)<R(6)$, so the component at 5 is exactly 25. Every seed prime has order divisible by 4 since $a$ is even. It is outside this tower and differs from 11, whose order is 10. Therefore $2^a+1$ divides $25\cdot13=325$. The even exponent is 6 or 8, and 257 does not divide 325. At 6 the seed already supplies the sole 13, while $25+1$ would supply a second 13. This proves 5 is simple for both bases.

Since $5+1$ now consumes the unique 3, $a$ is even and every other odd prime congruent to 2 modulo 3 is absent or has even exponent. This reduces $U_2$ to
$$
 V_2=U_2\prod_{q\in\{17,257,641,65537\}} F(q^2)/F(q).
$$
If 7 is absent or repeated at $b=2$, the three largest possible exceptional factors have product at most $F(13)F(19)F(31)$. Multiplication by $V_2$ gives less than $R(6)$. At $b=3$, the prime 7 is in the tower and 5 is an exception. The upper bound with 7 absent or repeated is $U_3[F(49)/F(7)]F(5)F(13)F(31)<R(6)$. This proves the core assertion.

## Excluding small binary exponents

The shifted components of 3, 5 and 7 already consume six powers of 2 in $2n$. At $a=6$, at most one further odd component is possible. The seed 65 forces its base to be 13. The exact remaining factor is $F(13)$, giving 87,360.

At $a=8$, the seed 257 forces a component $z=257^e$ with $e$ even, hence $z\ge257^2$. Its shift consumes one more power of 2. At most two further components can occur and their product of abundancy factors with $F(z)$ must equal $280/257$. Any one further component is at least 13 because 11 cannot be simple. The inequality $F(257^2)F(13)<280/257$ forces two components. Call them $x\le y$. Each shifted value consumes exactly one power of 2, so $x\equiv y\equiv1\pmod4$. If $x\ge25$, then $F(257^2)F(25)^2<280/257$. The only remaining prime power below 25 is 13 after imposing the congruence and excluding the already used bases and simple 17. But
$$
 F(13)F(85)>280/257> F(13)F(86)F(257^2).
$$
The required integer $y$ would lie strictly between 85 and 86.

At $a=10$, the seed is $25\cdot41$ and 5 is simple. Thus any remaining example has even binary exponent at least 12.
