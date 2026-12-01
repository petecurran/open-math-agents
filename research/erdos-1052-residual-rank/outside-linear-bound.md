# Classification when each outside prime is at most three times the binary exponent

Suppose that $n$ is unitary perfect, $a=v_2(n)$, and $X$ is the largest odd prime divisor of $n$ outside $S=2^a+1$, with maximum 1 for an empty set. **The numbers with $X\le3a$ are exactly 6, 60 and 87,360.** No absolute prime or exponent cutoff is assumed. This is an effective complement to the asymptotic lower bound for $X$. [Asymptotic argument](outside-prime-growth.md)

For $x=3a$ put $B(x)=\sum_{3\le p\le x}v_2(p+1)$ over primes. If $X\le x$, every odd prime of $n$ above $x$ divides $S$. The product identity gives
$$
 a+1\le B(x)+\sum_{p\mid S,\ p>x} v_2(p+1).
$$
Indeed each odd prime $p$ contributes $v_2(p^{v_p(n)}+1)\le v_2(p+1)$, and the binary successor contributes zero. Every seed prime has weight at most two, since $-1$ cannot be a power of 2 at a prime $7\bmod8$. When $a$ is even, the order of 2 at a seed prime is divisible by four, and its weight is one. For $k=\lfloor\log_2(x+1)\rfloor$ there are at most $\lfloor a/k\rfloor$ distinct seed primes above $x$, since their product divides $S<2^{a+1}$.

## An explicit cutoff for every larger exponent

Use the twelve odd primes through 41 as a wheel $W$, and let $\rho=\prod_{p\in W}(1-1/p)$. Write the weight sum as the sum over $j\ge1$ of the number of primes $p\equiv-1\pmod{2^j}$ up to $x$. For each $1\le j\le10$, all primes outside the wheel correspond to $t\le(x+1)/2^j$ such that $2^j t-1$ avoids every wheel prime. At each squarefree product of wheel primes, the prohibited values of $t$ lie in one residue class. Inclusion-exclusion bounds the count by $\rho(x+1)/2^j+2^{12}$, since the error in counting a residue class is at most one. For $j>10$ bound every count by $(x+1)/2^j$. Adding back the wheel primes gives
$$
 B(x)\le (\rho+2^{-10})(x+1)+10\cdot2^{12}+\sum_{p\in W}v_2(p+1).
$$
Whenever $3a+1\ge2^{23}$, the extra seed contribution is at most $2a/23$. The resulting affine upper bound has slope below one in $a$, and at the first integer $a=2,796,203$ its value is below $a+1$. Both comparisons use exact rational arithmetic. This excludes the full tail.

## Checking the finite range

For $3a\le1499$, the existing absolute classification supplies all candidates. Its five known numbers have respective $(a,X)$ values $(1,1),(2,3),(1,5),(6,7),(18,313)$. [Absolute census and certificate](outside-support-census.md)

Above this range the checker sieves all $2,795,703$ exponents below the analytic cutoff. The coarse weight bound leaves 522. At each of these, strip every prime up to $2^{16}$ from $S$, and add the exact weights only for the stripped primes above $x$. The remaining cofactor $T$ has at most $\lfloor\log_2(T)/16\rfloor$ distinct prime factors. At 203 exponents the same test needs additional known factors. The data file provides those factors, each of which the checker proves prime with PARI and divides out with all multiplicities. The residual size bound applies even to an unfactored composite. The final test excludes all 522. The computation certifies 663 distinct additional primes. The Cunningham tables supplied factor hints. [Checker](outside_linear_bound.py) · [Factor witnesses](outside-linear-seed-witnesses.json) · [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/)

~~~sh
python3 outside_linear_bound.py --gp gp
~~~
