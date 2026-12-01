# Large prime powers carry almost all of a component successor

Write $a=v_2(n)$, $S=2^a+1$ and $X=\max(\{1\}\cup\{p:p\mid n,\ p\nmid 2S\})$ for a unitary perfect number. Let $[N]_{\le y}$ be the full part of $N$ supported on primes at most $y$, with all multiplicities included. All logarithms are natural.

**Unrestricted seed estimate.** For every fixed $0<\kappa<1/104$, put $Y(e)=e\exp(\kappa\log e/\log\log e)$. Uniformly for prime bases $b$ as $e\to\infty$,
$$
       \log [b^e+1]_{\le Y(e)} = o(e\log b).
$$
In particular the part of $2^a+1$ supported on primes above $Y(a)$ has logarithm $(1-o(1))a\log2$. All those prime powers divide $n$. The estimate controls their aggregate size and includes arbitrary multiplicities.

**A finiteness consequence.** Fix $c<1$ with $c>0$ and $M\ge1$. There are only finitely many unitary perfect $n$ with both $X\le c a\log a$ and $v_r(n)\le M v_r(S)$ for every seed prime $r>X$. Exponents at the other primes and the number of primes are unrestricted. It also suffices that the latter constraint holds at all sufficiently large such $r$, with a fixed threshold.

More precisely there are a finite set $Q$ of odd primes and a $\delta>0$, depending only on $c$, with the following property. For all sufficiently large $a$ with $X\le c a\log a$, some $q\in Q$ has $e=v_q(n)\ge\delta a$. For every fixed $M\ge1$, the prime powers $r^{v_r(q^e+1)}$ meeting **all** the following conditions carry $(1-o(1))e\log q$ in summed logarithmic size:
$$
       r>X,\qquad r\mid S,\qquad
       v_r(q^e+1)>M v_r(S),\qquad v_r(q^{r-1}-1)>M .
$$
Here $M$ may be taken to be any integer. At $c=3/5$ one can always take $q=3$ and any $\delta<1/48$ eventually. Thus exponents near the earlier lower bound would force arbitrarily high orders of Wieferich lifting, at seed primes, for a base in a fixed finite set. The paper-and-pencil argument below does not assume that such lifting is bounded. [Near-threshold weight inequality](prime-valuations-near-threshold.md)

## Where the cyclotomic degree lies

Lean verifies the polynomial factorization, the sum of the degrees, and the odd complementary divisor for each index in the product. [CyclotomicSuccessorMass.lean](CyclotomicSuccessorMass.lean)

Factor $b^e+1=\prod_{d\mid e,\ d\text{ odd}}\Phi_{2e/d}(b)$. The indices $m=2e/d$ have total degree $e$. More precisely, choose a uniform odd integer $j$ from $[1,2e]$. The integer $d=\gcd(j,2e)$ occurs with probability $\varphi(2e/d)/e$. For any odd prime power $p^i\mid e$, the probability it divides $j$ equals $1/p^i$. Consequently
$$
 \mathbb E\log d\le \sum_{p\mid e}\frac{\log p}{p-1}=O(\log\log e).
$$
For $p\le(\log e)^2$, partial summation and Chebyshev's bound $\sum_{p\le x}\log p=O(x)$ suffice. Above this cutoff use $\sum_{p\mid e}\log p\le\log e$. Put $D=\exp(\sqrt{\log e})$. By Markov's inequality, the indices with $d>D$ contribute $o(e)$ total degree. Uniformly for $b\ge2$, Möbius inversion gives $|\log\Phi_m(b)-\varphi(m)\log b|\le\sum_{i\ge1}-\log(1-2^{-i})=O(1)$. There are at most $2\sqrt e$ indices. Thus the product from $d>D$ has logarithm $o(e\log b)$.

## Small primes in the remaining indices

Every remaining index $m$ is at least $2e/D$. For sufficiently large $e$, the elementary cyclotomic prime-divisor lemma bounds the exceptional contribution to each $\Phi_m(b)$ by $m$, and every other prime divisor is $1$ or $-1$ modulo $m$. The general Lucas-number version applies to $(b,1)$ because $\gcd((b+1)^2,b)=1$. There are at most $D$ remaining indices, so their exceptional contribution costs $O(D\log(2e))$. [Stewart, Lemma 1](https://arxiv.org/pdf/1008.1274)

Write $L=\log e/\log\log e$. In these residue classes there are only $O(D+D^2Y(e)/e)=\exp((\kappa+o(1))L)$ possible primes $r\le Y(e)$, by counting even the composite candidates. Each such $r$ that occurs has $r\ge 2e/D-1$ and $r\nmid b$. For all sufficiently large $e$, Stewart's Theorem 2 applied to $(b,1,2e,r)$ gives
$$
 v_r(b^{2e}-1)\le r\exp\!\left(-\frac{\log r}{52\log\log r}\right)\log b + v_r(2e).
$$
Its lower cutoff for $r$ depends only on the number of distinct prime factors of $b$, which is one here. Uniformly on the candidate range the first term is at most $e\exp((\kappa-1/52+o(1))L)\log b$. Count distinct primes once, multiply by $\log r\le\log Y(e)$ and add the total $v_r(2e)\log r\le\log(2e)$ after summing. The bound is $o(e\log b)$ because $2\kappa<1/52$. Together with the discarded indices and exceptions this proves the smooth-part estimate. [Stewart, Theorem 2](https://arxiv.org/pdf/1008.1274)

## Overlap with the seed

For a fixed odd prime $q$, suppose $e=v_q(n)\ge\delta a$ and $X\le a(\log a)^B$ with $B$ fixed. The smooth-part estimate shows that the contribution from $r\le X$ to $q^e+1$ has logarithm $o(e)$ since $X\le Y(e)$ eventually. Every larger prime of $q^e+1$ divides $S$ by the unitary identity. The gcd bound for multiplicatively independent integer $S$-units, applied to $2^{2a}$ and $q^{2e}$ with the fixed prime set $\{2,q\}$, gives
$$
 \log\gcd(2^a+1,q^e+1)\le
 \log\gcd(2^{2a}-1,q^{2e}-1)=o(e).
$$
Both exponents tend to infinity, and $\max(a,e)=O_\delta(e)$. The argument applies uniformly when $q$ belongs to a fixed finite set. [Corvaja and Zannier, introduction and gcd estimate](https://arxiv.org/pdf/math/0311030)

Put $G=\gcd(S,q^e+1)$. The part on shared primes with $v_r(q^e+1)\le Mv_r(S)$ divides $G^M$. On shared odd primes, lifting the exponent at the order of $q$ gives $v_r(q^e+1)=v_r(q^{r-1}-1)+v_r(e)$. Indeed the order divides both $2e$ and $r-1$, and $r$ divides $q^e+1$ but not $q^e-1$. Consequently the part where $v_r(q^{r-1}-1)\le M$ divides $G^M e$. These two discarded parts have logarithm $o(e)$. The full logarithm of $q^e+1$ is $e\log q+o(1)$, proving the assertion about simultaneous high multiplicities.

For $X\le c a\log a$ the finite-set weight inequality in the [preceding calculation](prime-valuations-near-threshold.md) supplies the required $Q$ and $\delta$. Explicitly choose a finite $Q$ and $k\ge1$ for which $c(1+d+(1-d)2^{-k})<1$, where $d=\prod_{q\in Q}(1-1/(q-1))$. Such choices exist by divergence of the sum of reciprocal primes. The inequality then gives $\sum_{q\in Q}v_q(n)\gg_c a$. Each successor divides $2n$, so $v_r(n)\ge v_r(q^e+1)$ for odd $r$. Bounded relative valuations on the large seed primes are therefore incompatible with $a\to\infty$. The event's bounded-$a$ finiteness step completes the restricted finiteness proof. [Event reduction R3](https://lefttosolve.com/p/Erdos1052.erdos_1052)

The arithmetic replay checks the exact index-degree distribution for $1\le e\le180$, 900 evaluated cyclotomic products, the small-prime order exceptions, and the gcd and lifting inequalities for 5,372 finite test cases. These controls check the finite identities. The asymptotic proof uses the cited theorems. [Replay](cyclotomic_smooth_mass.py)
