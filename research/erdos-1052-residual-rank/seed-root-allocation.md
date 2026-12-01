# Composite odd parts of the binary exponent force several simple seed primes

For a unitary perfect $n=2^a m\prod_{p\in S}p$, take $m$ odd and coprime to the set $S$ of distinct odd primes. The cofactor contains full prime powers, and every odd component outside it is simple. Call an element of $S$ dividing $2^a+1$ a simple seed prime. The strongest application below takes $m=c$, the exact product of the repeated odd components.

**If the odd part of $a$ is composite and $c\le10^{12}$, at least two distinct simple primes must divide $2^a+1$.** This is an exclusion of every solution with zero or one such prime, for arbitrarily large $n$, exponents and numbers of other prime divisors. The fifth known number has $a=18$, $c=625$ and three simple seed primes, 13, 37 and 109. This result is a computer-assisted proof in a restricted class.

## The unrestricted counting bound

Let $g=\gcd(2^a+1,m)$, let $u$ be the odd part of $a$, and suppose at most $k$ simple seed primes occur. Then $2^a+1=g\prod_{p\in T}p$ for a set $T$ of at most $k$ distinct primes, all coprime to $g$. This follows by taking odd valuations of the unitary-perfect identity. If $\Omega(u)\ge k$, write $p_1,\ldots,p_k$ for the smallest $k$ prime factors of $u$ counted with multiplicity and set $s=a/(p_1\cdots p_k)$. Then
$$
                              2^s+1\le g .
$$
For $k=0$ the conclusion includes all $a$. If $\Omega(u)\ge k+1$, at least one further odd factor remains in $s$, at least as large as every removed prime, so
$$
                      a\le s^{k+1}.
$$
In particular a fixed repeated core and a fixed bound of $k$ simple seed primes allow only finitely many exponents with at least $k+1$ odd prime factors counted with multiplicity. This includes powers of a single odd prime.

For the proof, start with $2^s+1$ and multiply the exponent successively by the $k$ odd primes. Each old seed divides the new seed. If the old power of two is $x\ge2$, the quotient is $(x^p+1)/(x+1)\ge x+1$, since $(x+1)^2\le x^3+1\le x^p+1$. Thus the final seed is a product of $k+1$ integral blocks, each at least $2^s+1$. Each simple seed prime can occur in only one block, with exponent one. At least one whole block divides $g$. Pairwise coprimality of the blocks is unnecessary. [Lean checks of the geometric bound, allocation and exponent inequality](SeedRootAllocation.lean)

## Exact census for repeated odd cores through one trillion

At $k=1$, put $p$ equal to the smallest odd prime divisor of $a$, $s=a/p$, and $T=2^s+1$. Under the composite-odd-part hypothesis we have $a\le\lfloor\log_2(10^{12}-1)\rfloor^2=1521$ and $T\le10^{12}$. If $2^a+1>10^{12}T$, the sole simple seed prime, if present, cannot divide $T$. Otherwise the remaining seed factor would exceed the entire core. Hence in this case the least powerful multiple of $T$ must be at most the cutoff. For an integer of factorization $\prod r^e$, that least multiple is $\prod r^{\max(e,2)}$.

These tests leave 39 seeds for complete factorization. The replay checks their products and proves primality for all 100 distinct listed primes with PARI/GP. It tries no simple prime or each seed prime of valuation one in turn. The minimum powerful core needed for the rest leaves 23 choices at the twelve exponents 9, 15, 18, 21, 25, 27, 30, 33, 35, 39, 45 and 49. [Self-contained factor data](single-seed-factors.json) · [Cunningham tables used for the factor hints](https://homes.cerias.purdue.edu/~ssw/cun/)

At each mandatory base the generator ranges over all higher exponents within the core limit. The coprime remaining powerful part is uniquely $x^2y^3$ with $y$ squarefree, with no coprimality requirement between $x$ and $y$. This follows prime by prime by putting a copy in $y$ precisely for odd exponents. A separate direct enumeration checks the generator through 50,001. The full census examined 270,945 core/exponent pairs.

For each pair, start with the odd-prime demands in $2^a+1$ and in every repeated component increment. A newly supplied prime outside the core must occur exactly once, so its increment adds further demands. A repeat or an excess at any fixed base rules out the case, as does exceeding the binary valuation $a+1$. Every simple prime is obtained this way: an omitted one would need a larger omitted simple prime as supplier, contradicting maximality. The final ledger must meet all fixed valuations and the exact abundance identity. All five known numbers are independently reconstructed as positive controls before the census. This computation returned no solution. [Trillion-core replay](single_seed_powerful.py)

There is a separate census for arbitrary odd cofactors $m\le100001$, allowing part of $m$ to be squarefree. The necessary seed factorizations leave eight exponents and 2,961 pairs $(a,m)$. A distinct implementation reconstructs the forest from all roots outside $m$ and checks the unitary sum directly. No solution survives. In particular the previous two-tree classification at a nonclosed cofactor needs no comparison of tree weights whenever the odd part of $a$ is composite: one root is already supplied by $\sigma^*(m)$, leaving at most one possible simple binary-seed root. [Independent cofactor census](single_seed_census.py) · [Two-tree classifications](normalized-forest-roots.md)

~~~sh
python3 single_seed_powerful.py --gp gp
python3 single_seed_census.py
~~~
