# Three exceptional primes at every prime base

Fix any prime $b$, and let $P_b$ consist of all odd primes $p$ for which $\operatorname{ord}_p(2)$ divides $2b^t$ for some $t\ge0$. The unitary perfect numbers having at most three distinct odd prime divisors outside $P_b$ are exactly
$$
 6,\quad 60,\quad 90,\quad 87{,}360.
$$
Every one of the four qualifies for every prime $b$. Thus every other unitary perfect number has at least four odd prime divisors outside **each** individual $P_b$. In particular if $a=v_2(n)$ is a power of a prime, every other example needs at least four odd prime divisors outside $2^a+1$, since the seed primes all have order dividing $2a$.

The [proof at $b\ge5$](three-exception-period.md) and the [dyadic proof](dyadic-three.md) leave $b=3$. This final case is a written proof with two exact arithmetic verifiers. The [one-exception classification](PrimePowerPeriodOne.lean) and [uniform tower bound](PrimePowerPeriodMass.lean) have Lean proofs. [Primary verifier](ternary_three.py) · [Independent integer-product verifier](ternary_three_crosscheck.py)

## Restricting the remaining exceptional components

Write $a=v_2(n)$, $F(z)=1+1/z$, and $R(a)=2^{a+1}/(2^a+1)$. The product of the odd component factors is $R(a)$. By the [simple-core proof](small-base-three.md), a further candidate has even $a\ge12$ and 3, 5 and 7 to exactly the first power. All other odd primes congruent to 2 modulo 3 have even exponent if present. The [two-exception classification](two-exception-period.md) forces exactly three exceptions. One is 5. Write $x\le y$ for the other two prime powers. Since the pure tower factor is less than $1.650573$ and $1.650573F(5)F(220)^2<R(12)$, we have $x<220$. An odd prime $p$ belongs to $P_3$ exactly when its order divides $2\cdot3^{v_3(p-1)}$. Filtering by this and the parity restriction leaves 20 possibilities for $x$.

The seed $S=2^a+1$ is odd and divides $n$ by the unitary product identity. Each of its prime divisors has order divisible by 4 because $a$ is even. None belongs to $P_3$, so $S\mid5xy$. In particular $y\ge S/(5x)$.

## A finite estimate for the entire remaining tower

Retain 3, 7 and the six head primes $19,73,163,487,1459,2593$. The reciprocal sum of all other distinct tower primes in any finite subset is less than $1/3000$.

At its first positive level $j$ a tower prime divides $2^m-1$ with $m=2\cdot3^j$ and is 1 modulo $m$. For $1\le j\le12$, check integers $1+km$ below $8192m$. Primes at or above that cutoff have total reciprocal sum at most $1/[8192(13+\lfloor\log_2 m\rfloor)]$ because their product divides $2^m-1$. Add $1/p$ for every detected non-head prime. For the higher levels take $u=\lfloor\log_2(2\cdot3^{13})\rfloor$. The harmonic estimate bounds their sum by $\sum_{k\ge0}(u+k+1)/2^{u+k}=(u+2)/2^{u-1}$. The resulting rational bound is less than $1/3000$. The remaining abundancy product is therefore at most $3000/2999$.

The independent computation instead tests $z^2+z+1$ with $z=2^{m/3}$ modulo the candidate integers. It skips integers sharing a factor with the retained primes and charges every remaining divisor detected, including any composites. This produces the stricter upper bound $1/3500$.

## Exact product and divisibility checks

For each of the six head primes, enumerate the exact positive exponents with prime power at most 10,000. One extra case combines absence and all higher exponents, with factor between 1 and $F(p^{e_0})$ for the first omitted exponent $e_0$. There are 192 rows. For each row and each $x$ compute lower and upper bounds $L,H$ for the odd product before including $F(y)$. These bounds include the fixed core, the six head contributions, $F(x)$ and the upper tail factor. The product after including $F(y)$ must reach $R(a)$.

Every exactly specified odd component $z$ supplies all prime factors of $z+1$ to $2n$. Reject a row if an exact component cannot absorb its incoming multiplicity. Also reject if the known shifts force two different outside bases beyond 5 and the base of $x$, since only $y$ remains. The elementary bounds $L\ge2$ and $HF(x)<R(12)$ are also impossible. In every remaining row,
$$
 H\left(1+\frac{5x}{2^{40}+1}\right)<R(40).
$$
The lower bound on $y$ and monotonicity of $R$ therefore exclude all $a\ge40$ in this finite calculation.

For even $12\le a<40$, the quotient $d=S/\gcd(S,5x)$ must divide $y$ and exceeds 1, since $5x<1100<S$. Reject $d$ unless it is a power of an outside prime $q$ distinct from 5 and the base of $x$. Include the valuations of $S$ in the incoming multiplicities. Each surviving case must have $y=q^h$ with $h$ large enough to absorb the incoming copies of $q$, respect $y\ge x$ and the parity restriction. The even number $y+1$ contributes at least one factor of 2 to $2n$. After these checks, every unresolved case has $HF(q^{h_{\min}})<R(a)$ or $L>R(a)$.

Both programs exclude every configuration. The second uses a head threshold of 20,000, multiplies shifted components as integers, and removes their tower divisors before testing whether the remaining product can divide $5xy$. The four positive examples follow from direct multiplication and each has at most three odd primes other than 3.
