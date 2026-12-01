# At least four odd bases outside the simple seed primes

For a unitary perfect number $n$, write $a=v_2(n)$ and $S=2^a+1$. Let $E$ consist of every odd prime divisor of $n$ except the primes that divide $S$ and occur exactly once in $n$. Thus $E$ contains every outside prime and every repeated odd prime. **The only unitary perfect numbers with $|E|\le3$ are 6, 60, 90 and 87,360.** In particular every sixth number has at least four distinct primes in $E$. The rest of the odd prime divisors, the exponents, and the magnitude of the number are unrestricted.

If all members of $E$ are at most 1,499, the [complete outside-prime census](outside-support-census.md) leaves the five known numbers. The fifth has seven outside primes and the additional repeated seed prime 5, giving eight members of $E$. The four smaller examples have respectively zero, one, two and two members. The complete low-exponent census also allows us to assume $a\ge16$ in the rest of the proof. [Low binary exponents](small-binary-exponents.md)

## Which primes can divide a successor?

Write $r$ for any simple seed prime. It receives its entire prime valuation from $S$. Consequently **no odd component successor can be divisible by any simple seed prime**. For every odd component, its successor therefore has odd part supported on $E$. In particular
$$
       r+1=2^w\prod_{p\in E}p^{i_p},\qquad w\in\{1,2\}.
$$
The binary weight bound for seed primes is reviewed in the [outside-support calculation](outside-support-census.md). When $a$ is even, $-1$ is a square modulo each seed prime, so it is 1 modulo 4 and $w=1$.

For distinct possible simple roots, an upper bound $m<1$ for $\sum 1/(r+1)$ bounds their entire gain $\prod(1+1/r)$ by $1/(1-m)$. This follows by multiplying $1-1/(r+1)$ and using the finite product inequality $\prod(1-x_i)\ge1-\sum x_i$. All sums below over nonnegative powers are geometric. Distinct primes give distinct exponent tuples.

## No two large exceptions among three

Suppose one exceptional base is $p$ and there are $k=1$ or 2 others all at least $L=313$. For $p\ge5$, single out the possible root 3. The remaining root sum is at most
$$
 m=\tfrac34\left(\frac54\left(\frac{313}{312}\right)^k-1\right).
$$
The subtraction removes the term in which the odd part of $r+1$ is one. The total abundancy is at most $(1+2^{-16})(4/3)(6/5)(314/313)^k/(1-m)$. This is less than two even at $k=2$, where its exact value is $819018707091/410195223310$.

If $p=3$ is an outside prime, $a$ is even and only $w=1$ is available. Use $m=\tfrac12((3/2)(313/312)^k-1)$ and small gain $4/3$. If 3 is a repeated seed prime, it cannot be a simple root. Use $m=\tfrac34((3/2)(313/312)^k-1)$ and small gain at most $10/9$. Both bounds are below two at $k=1,2$. With just one large exception a missing small base can be added to the bound as a fictitious 5. The zero-exception case is already in the bounded census. This proves the classification for at most two exceptions. For three, an unclassified number would have two smaller exceptions $p<t<313$ and one exceptional prime $Q\ge1499$.

## The two smaller exceptional powers

The checker enumerates all pairs $p<t<313$. A first geometric bound sometimes suffices immediately. Otherwise the exponents at each base are split into 1 through 5 and at least 6. In the latter case grant unitary gain at most $1+p^{-6}$ and allow unlimited valuation capacity at $p$. For a specified exponent $e$ at $p$, remove 2 and $t$ from $p^e+1$. The residual must be one or a pure power of $Q$, since no other odd bases can receive odd-component successors. The analogous test is applied at $t$. Any specified powers of $Q$ must agree on the base. This either rules out the assignment, forces a concrete $Q$, or leaves both specified residuals equal to one.

In the last case enumerate $z=p^it^j\le10000$, including $z=1$. Retain $r=2^wz-1$ only when it is a prime distinct from $p,t$ and has even order at base 2. Group by the necessary value $\alpha=v_2(a)=v_2(\operatorname{ord}_r 2)-1$. A further class covers all larger or missing values of $\alpha$ with no retained roots. For a root of half-order $d$, any permitted $a$ is an odd multiple of $d$. When an exceptional prime of exponent one already divides $2^d+1$, this root is impossible because that exceptional base would instead be a simple seed prime.

Subtract from each finite valuation capacity the amounts required by the other specified successor. Subtract a further one at a base whose order is exactly $2^{\alpha+1}$, since it must divide the seed. Each possible head root then uses $i$ units at $p$ and $j$ at $t$. The code first tries the gain of the whole retained set. Where necessary a finite knapsack calculation keeps the largest rational product of gains at each used pair of capacities, permitting any subset. It combines these gains with the upper gains of the three exceptional components and the binary component.

For all omitted roots the sum of reciprocals of successors is at most
$$
 c_\alpha\left[
 \frac p{p-1}\frac t{t-1}\frac1{1498}
 +\frac p{p-1}\frac t{t-1}-
 \sum_{p^it^j\le10000}\frac1{p^it^j}
 \right],
$$
where $c_0=3/4$ and $c_\alpha=1/2$ otherwise. The first term includes every positive power of $Q$, and the remaining terms include the large $Q$-free odd parts. If $Q$ itself appears as an additional candidate root in a relaxed upper bound, the excess only enlarges that bound.

Every profile without a forced $Q$ has total upper gain strictly below two. The specified residuals allow 49 triples with a concrete $Q$. At each triple take the allowed set of outside primes to be $\{p,t,Q\}$ and run the complete multiplicity and valuation census. This grants the triple every compatible exponent regardless of the originating profile. The triples give a maximum binary ceiling of 18. Across 289 possible triples and exponents, 116 valuation-search states return only 6, 60 and 90. All primality, capacity and gain checks are exact. [Rational bounds and all forced triples](exceptional_seed_bases.py) · [All-support completion routine](outside_seed_census.py)

Run `python3 exceptional_seed_bases.py --gp gp` from the research directory. The proof also uses the immutable 1,499 outside-prime census for the bounded case.
