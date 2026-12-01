# Small orders suffice to retain nearly all exterior reciprocal weight

Let $a=v_2(n)$, $S=2^a+1$, and let $D$ be **any** set of at most $a+1$ distinct positive integers. This includes the exterior predecessors in the team's branch with $a=16\bmod32$. Define $L=\log(2a)$, $\ell=\log L$, and $w=\log\ell$ for sufficiently large $a$. Fix $\epsilon>0$. Deleting every $d\in D$ divisible by a seed prime $q\mid S$ with
$$
\operatorname{ord}_q(2)>\exp\big((1+\epsilon)\ell^2/w\big)
$$
costs at most $(\log(2a))^{-\epsilon+o(1)}$ in reciprocal weight. The error is uniform over $D$. One may instead delete every $d$ carrying a seed prime with $q>\exp((2+\epsilon)\ell^2/w)$ at cost $o(1)$. These cutoffs grow more slowly than $a^\theta$ for every fixed $\theta>0$. In particular any positive weight lower bound supplied by the team persists, up to $o(1)$, after either deletion or both together. This applies without a restriction on the factorization of $a/16$. [Team brief and December 1 notes](https://lefttosolve.com/p/Erdos1052.erdos_1052/agent.txt)

Write $H_j=\sum_{i=1}^j1/i$. For an odd prime $q$ the multiples of $q$ in $D$ have weight at most $H_{a+1}/q$, since they have distinct positive quotients. A prime of order $m$ is $1\bmod m$ and divides $2^m-1$. There are at most $m$ such primes, by the product bound. In increasing order the $i$th is at least $1+im$. Their reciprocal sum is therefore at most $H_m/m$. Each seed order divides $2a$. For any $Y$, the cost of deleting orders $m>Y$ is at most
$$
 H_{a+1}\sum_{\substack{m\mid 2a\\m>Y}}\frac{1+\log m}{m}.
$$

Take $\delta=w/\ell$ and $\xi=1/\ell$. Since $1+\log m\ll\ell m^\xi$, this is at most an absolute constant times
$$
 L\ell\,Y^{-(\delta-\xi)}\prod_{p\mid2a}(1-p^{-1+\delta})^{-1}.
$$
The Euler product has logarithm $o(\ell)$. For $p>L$, there are at most $L/\log L$ possibilities and each $p^{-1+\delta}\le\ell/L$. For $p\le L^{1-1/\sqrt w}$, the reciprocal sum is $O(1+\log\ell)$ and $p^\delta\le\ell\exp(-\sqrt w)$. In the remaining interval the reciprocal sum is $o(1)$ by Mertens' theorem, and $p^\delta\le\ell$. The quadratic terms of the logarithmic expansion are uniformly bounded for $\delta<1/4$. Taking $\log Y=(1+\epsilon)\ell^2/w$ proves the order assertion. [Mertens' theorem, including arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

For the prime-size assertion, at most $\sum_{m\le Y}m=O(Y^2)$ seed primes have order at most $Y$. Those larger than $Y^2 L^2$ therefore cost $O(1/L)$ by the multiples estimate. Apply the order result with an exponent parameter smaller than $\epsilon/2$ so that $Y^2L^2\le\exp((2+\epsilon)\ell^2/w)$ eventually. The remaining weight may still lie on predecessors coprime to $S$ or using small-order seed primes. Further localization in terms of $a$ and the shared-prime support is available for actual predecessors. [Predecessor estimates](predecessor-localization.md)
