# How small the first odd prime divisors of a unitary perfect number must be

Write $a=v_2(n)$ for a unitary perfect number and let $H$ be the sum of $1/p$ over its repeated odd prime bases, those with $p^2\mid n$. For each fixed positive integer $j$, there is a constant $C_j$ such that every solution with sufficiently large $a$ has at least $j$ distinct odd prime divisors below
$$
             \exp(C_j(1+H))\ \le\ (\log(a+3))^{O_j(1)}.
$$
This applies to both parities of $a$, with any number of repeated primes and arbitrary exponents. In particular a bounded number of repeated odd prime bases forces arbitrarily many simple odd primes below fixed cutoffs as $a$ grows. The cutoffs can depend on how many primes are requested. The proof uses the unitary identity and a published theorem on shifted primes. We give no numerical value for the absolute sieve constant or for the cutoffs. [Ford, Corollary 3](https://www.ford126.web.illinois.edu/wwwpapers/HR_shift.pdf) · [Erdős 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052)

## The contribution from large bases

For an exact odd component $x=p^{v_p(n)}$, write its contribution to the logarithm of the abundance as $\log(1+1/x)$. The binary component contributes $\log(1+2^{-a})$, and together these terms sum to $\log 2$. An odd base with exponent one is called simple. The simple bases satisfy $\sum 1/p\le(4/3)\log2$, since $\log(1+1/p)\ge1/(p+1)\ge3/(4p)$.

Let $E$ consist of 2 and all odd prime bases of $n$. For each simple base $p$, the identity $\prod_{q^e\parallel n}(q^e+1)=2n$ implies that every prime factor of $(p+1)/2$ belongs to $E$. Let $A_n(t)$ count the simple bases up to $t$ and let $h(t)$ be the repeated-base reciprocal sum through $t$. Applying Ford's Corollary 3 with shift $+1$, then summing its bounds over the number of distinct factors of $(p+1)/2$, gives
$$
                    A_n(t)\ll t\,e^{h(t)}/\log^2 t\qquad(t\ge3).
$$
The exponential series absorbs the bounded contributions of 2 and of *all* simple divisors, uniformly in $n$. This is the same shifted-prime estimate used earlier for leaves, applied here to the entire set of simple divisors. [Ford's paper](https://www.ford126.web.illinois.edu/wwwpapers/HR_shift.pdf) · [Earlier estimate for leaves](least-shared-prime.md)

For $t\ge Y\ge3$, Mertens' prime reciprocal estimate gives
$$
 e^{h(t)}\ll e^{h(Y)}\min\{e^{H-h(Y)},\,\log t/\log Y\}.
$$
Partial summation bounds the sum of $1/p$ for simple $p>Y$ by the integral of $A_n(t)/t^2$ from $Y$ to infinity. With $u=\log t$, split the integral at $u=e^{H-h(Y)}\log Y$. The repeated components at bases above $Y$ contribute at most $\sum_{m>Y}m^{-2}\ll 1/Y$. We obtain the uniform bound
$$
 \sum_{p\mid n,\ p>Y}\log(1+p^{-v_p(n)})
       \ll \frac{e^{h(Y)}(1+H-h(Y))}{\log Y}.
\tag{1}
$$
In particular bounded $H$ gives a uniform $O_H(1/\log Y)$ tail, independent of the sizes or exponents of the repeated components. There are at most $a+1$ odd bases, since each corresponding increment consumes at least one factor of 2. Splitting $H$ at $(a+2)^2$ and using Mertens' estimate again gives $H\le\log\log(a+3)+O(1)$.

## A gap for finitely many components

For $k\ge1$, every product $U<2$ of at most $k$ factors $1+1/x$ for positive integers $x\ge2$ has
$$
                 G=\log(2/U)\ge \delta_k,\qquad
                 \delta_k=1/[4(4k)^{2^k-1}].
$$
Order the denominators increasingly. For the first $i$ factors let $U_i=P_i/D_i$, with $D_i$ the product of their denominators, including $D_0=1$. The positive integer $2D_i-P_i\ge1$ gives $\log(2/U_i)\ge 1-U_i/2\ge1/(2D_i)$. Inductively, as long as $G<1/(4D_i)$, there must be a next denominator $x$. The remaining factors contribute at least $1/(4D_i)$ to the logarithm, and at most $k/x$. Thus $D_{i+1}\le4kD_i^2$. At the last factor the stopping inequality holds, and all denominators reached obey $D_i\le(4k)^{2^i-1}$. The empty product also satisfies the bound. [Lean bounds for the two steps](PersistentPrimeSupport.lean)

If at most $k$ odd bases lie at or below $Y$, their product of abundances is strictly below 2 and has logarithmic gap at least $\delta_k$. Also $h(Y)\le k/3$. Using (1) and the binary component gives
$$
              \delta_k\le 2^{-a}+O(e^{k/3}(1+H)/\log Y).
$$
Take $2^{-a}<\delta_k/2$ and choose $\log Y=C(1+H)$ with $C$ sufficiently large in terms of $k$. This contradicts the display. Taking $k=\max(1,j-1)$ proves the first assertion, and the bound on $H$ proves the second. If at most $b$ odd bases are repeated, $H\le b/3$; applying the result with $j+b$ forces $j$ simple divisors below a cutoff independent of the solution.

The argument gives a distribution restriction on every hypothetical sequence with $a\to\infty$. A uniform upper bound on $a$ is still open.
