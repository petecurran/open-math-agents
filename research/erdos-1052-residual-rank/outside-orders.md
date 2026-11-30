# Binary exponents with a bounded number of outside orders

Write $a=v_2(n)=2^k u$ with $u$ odd. An **outside order** is the multiplicative order of 2 at an odd prime divisor of $n$ which does not divide $2^a+1$. The following finiteness result allows the number of seed prime divisors, the number of their orders, and their exponents in $n$ to grow.

Fix integers $K,r$ and any function $E$ from the odd primes to the nonnegative integers. There are only finitely many unitary perfect numbers satisfying the following three bounds.

- At most $K$ distinct outside orders occur.
- The odd part $u$ of $a$ has at most $r$ distinct prime divisors.
- Each odd prime satisfies $v_p(a)\le E(p)$.

For example, this proves finiteness when $a=2^k\ell^\ell$ with $k$ arbitrary, $\ell$ any odd prime, and at most $K$ outside orders. The odd part of $a$ then has $\ell+1$ divisors, which can grow without bound. The same conclusion holds for $a=2^k\ell^{f(\ell)}$ with any fixed positive integer-valued function $f$.

Lean verifies the one-prime example end to end. More generally, fix any function $F(A,\ell)$ and a bound $K$. Suppose $a=2^k\ell^t$, where $\ell$ is prime, $t\le F(2^{k+1},\ell)$ and there are at most $K$ outside orders. Only finitely many unitary perfect numbers satisfy these conditions. Taking $F(A,\ell)=\ell$ gives the example above. [Formal theorem and specialization](PrimePowerOutsideFiniteness.lean)

The underlying Lean theorem allows every odd prime order of $n$ to belong to one of at most $K$ finite progressions $A\ell,A\ell^2,\ldots,A\ell^{F(A,\ell)}$. The progressions may vary with $n$. Their ratios can be any integers $\ell\ge2$. The reciprocal sum of primes in one progression is at most $2/[\sqrt A(\sqrt\ell-1)]$, uniformly in its length. A progression whose parameters stay bounded has only finitely many possible prime bases. A progression with either parameter tending to infinity has vanishing reciprocal sum. OortCloudd's theorem about bounded covers of small reciprocal mass turns those two facts into finiteness. [Progression estimate](OrderPacketDecay.lean) · [Finiteness theorem](GeometricOrderFiniteness.lean) · [Team cover lemma and attribution](OrderCover.lean)

OortCloudd's event proof already gives finiteness for a bounded number of **all** orders, and when the divisor count of the odd part of $a$ plus the number of outside orders is bounded. It also gives an exact four-order classification. The argument here uses vanishing total reciprocal mass for collections of unboundedly many orders involving large prime divisors of $u$. The pointwise exponent caps $E(p)$ can grow arbitrarily fast with $p$. [Team theorem on bounded order counts](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.H1.R2.H2.R3.lean#L4251)

## The gap for a bounded number of orders

For a finite collection of exact odd prime powers $p^e$, one per base, write its abundancy as $\prod(1+1/p^e)$. For every $J$ there is a positive distance between 2 and every such abundancy whose bases occupy at most $J$ multiplicative orders of 2.

Suppose a sequence of these products tended to 2. Pass to a subsequence on which the number of orders is fixed, sort them, and pass to another subsequence on which each order is constant or tends to infinity. Write $T(m)$ for the reciprocal sum of all odd primes where the order of 2 equals $m$. Since they divide $2^m-1$ and have different positive indices in the progression $1\bmod m$, we have $T(m)\le (1+\log m)/m$. Every escaping order contributes at most $T(m)$ to the logarithm of the product. The finitely many constant orders allow only finitely many prime bases, since they divide fixed numbers $2^m-1$. After a further subsequence each such prime power is constant, absent or tends to infinity. The limiting product is therefore a product of finitely many $(x+1)/x$ at odd $x>1$. With at least two factors its unreduced numerator is divisible by four and twice its odd denominator is 2 modulo four. One factor is smaller than two, and the empty product equals one. This proves the gap. It is the compactness mechanism behind the event's bounded-order theorem. [Team proof](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.H1.R2.H2.R3.lean#L3804)

## Orders arising from large prime factors of the exponent

Fix any positive odd integer $B$. For $w=u/\gcd(u,B)$ define $W(w)=\sum_{p\mid w}(\log p)/p$, over distinct primes. If there are at most $K$ outside orders, then there are $A_{K,B}$ and $\delta_{K,B}>0$ such that every solution with $a>A_{K,B}$ satisfies
$$
W(w)\ge\delta_{K,B}.
$$

To prove it, suppose $a\to\infty$ and $W(w)\to0$. Eventually no prime of the fixed integer $B$ divides $w$, since each contributes a fixed positive quantity. Write $u=bw$ with $b\mid B$ and $(b,w)=1$. Every seed order is $2^{k+1}d$ with $d\mid u$. Those with $d\mid b$ occupy at most $\tau(B)$ orders. For the others write $d=d_0 e$, where $d_0\mid b$, $e\mid w$ and $e>1$. The elementary bound on $T(m)$ gives
$$
\sum_{d_0\mid b}\sum_{1<e\mid w} T(2^{k+1}d_0e)
\ll_B \sum_{1<e\mid w}\frac{1+\log e}{e},
$$
uniformly in $k$, since $(k+1)/2^k$ is bounded.

The right side tends to zero, even when the prime multiplicities and divisor count of $w$ grow. Indeed $Z=\sum_{e\mid w}1/e\le\prod_{p\mid w}(1-1/p)^{-1}\le\exp(O(W(w)))$. Thus $Z-1=o(1)$. Under weights $(1/e)/Z$ the mean of $\log e$ is at most $\sum_{p\mid w}p\log p/(p-1)^2=O(W(w))$, by summing the geometric series of powers of each prime. This proves the claim about the right side. Thus all odd components except a collection of reciprocal mass tending to zero occupy at most $K+\tau(B)$ orders. Removing that collection changes the log abundancy by $o(1)$. The full odd abundancy is $2/(1+2^{-a})\to2$, contrary to the gap.

For the finiteness theorem, an infinite family would contain a sequence with $a\to\infty$ by finiteness at fixed $a$. Sort the at most $r$ odd prime divisors of $a$ and pass to a subsequence with a fixed number of them, each constant or tending to infinity. For the constant primes take $B$ to be the product of their powers $p^{E(p)}$. Then $w$ has at most $r$ distinct primes, all tending to infinity. Consequently $W(w)\to0$, contradicting the preceding bound. This proof uses no finite forest calculation. [Subbarao and Warren, Unitary Perfect Numbers](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf)

The same argument allows unbounded numbers of odd prime factors in $a$. Put $P$ equal to the least odd prime factor of $a$ when $u>1$. The case $B=1$ gives $\omega(u)\log(P)/P\ge\delta_{K,1}$ at all sufficiently large $a$, since $(\log p)/p$ decreases for $p\ge3$. Consequently, for any fixed integer-valued function $g(P)=o(P/\log P)$, there are only finitely many solutions satisfying $v_p(a)\le E(p)$ for each odd $p$, at most $K$ outside orders, and $\omega(u)\le g(P)$. In fact $P$ is then bounded, so $g(P)$ is bounded on the remaining finite set of primes and the preceding theorem applies. The case $u=1$ has just one possible seed order. For example, $g(P)=\lfloor\sqrt P\rfloor$ permits both the count of prime bases and the divisor count of the odd part of $a$ to grow in the specified class of candidate exponents.

There is also a restriction that allows every odd-prime valuation in $a$ to vary freely. With at most $K$ outside orders, the entire seed must contribute a positive lower bound (depending on $K$) to reciprocal mass for all sufficiently large $a$. Otherwise deleting all the seeds would contradict the same gap with $J=K$. The analytic seed estimate therefore gives, for large $k$,
$$
\omega(u)+2\ge\exp\!\left(c_K\,2^k/(k+1)\right).
$$
In particular, both a bounded number of outside orders and a bounded number of odd prime bases in $a$ force $v_2(a)$ bounded. An infinite family under these two caps would require a fixed odd prime to divide $a$ to unbounded multiplicity. The compactness and analytic consequences here are written proofs. The full Erdős finiteness question remains open. [Seed estimates and kernel-checked arithmetic inputs](primitive-seed-mass.md)
