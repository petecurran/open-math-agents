# A prime in a prescribed residue class must supply every low-residue component

Write $n=2^a\prod p^{e_p}$ for a unitary perfect number, with the product over its odd prime divisors. If $t\ge1$ and $2^t\mid a$, there is an odd prime divisor $r$ with
$$
                  r\equiv1\pmod{2^{t+1}},\qquad 2^t\nmid e_r .
$$
More precisely, every odd prime divisor $q\not\equiv1\bmod 2^{t+1}$ is reachable from such an $r$ along successive relations $p'\mid p^{e_p}+1$. After the initial vertex the path stays outside the residue class. Every intermediate exponent is indivisible by $2^t$. In particular every unitary perfect number with even $a$ has a prime $1\bmod4$ at an **odd** exponent. If $3\nmid n$, this gives an odd-exponent prime $1\bmod12$, since in that case $a$ is even and every odd exact component is $1\bmod3$. Subbarao and Warren established the latter two facts. [Original paper, Lemma 2](https://doi.org/10.4153/CMB-1966-018-4)

**A complete four-simple-prime case.** Among unitary perfect numbers with at most four odd primes occurring once, suppose every *repeated* prime $1\bmod12$ has even exponent. The complete list is $6,60,90,87360$. This includes mixed exponents at the other primes. More generally a solution beyond this list would require, for every repeated $q=3\bmod4$, a path to $q$ from a repeated prime $r=1\bmod12$ of odd exponent at least three. Each intermediate vertex is a repeated prime $7\bmod12$ with odd exponent. The path cannot stop at a simple prime. The argument uses the live team's four-simple classification of the simple support and its proof that $11^2$ is an exact component. It allows any number of square or higher-power components. [Four-simple support and team attribution](four-simple-four-squares.md) · [Event board](https://lefttosolve.com/p/Erdos1052.erdos_1052)

## Exponent divisibility and the product over a set of primes

Call a base high if it is $1\bmod 2^{t+1}$, and low otherwise. If $2^t\mid e$ and an odd prime $q\mid x^e+1$, the order of $x$ modulo $q$ divides $2e$ and does not divide $e$. It contains the full 2-power of $2e$, so $2^{t+1}\mid q-1$. This applies both to the binary increment and to all odd components with $2^t\mid e_p$. [Lean proof](DyadicSupplierCut.lean)

The unitary identity allocates the full prime power $q^{e_q}$ among the increments $p^{e_p}+1$ and $2^a+1$. If a nonempty set $L$ of low bases received all its supply internally, then
$$
         \prod_{q\in L}q^{e_q}\ \mid\
             \prod_{q\in L}\operatorname{oddpart}(q^{e_q}+1).
$$
Each odd part on the right is at most $(q^{e_q}+1)/2<q^{e_q}$. The strict product inequality precludes divisibility. For a chosen low $q$, take all its low ancestors, including $q$ itself. An edge into this set from outside must come from a high base, since any low source would be another low ancestor. The binary increment cannot supply it. The exponent of the high source and every intermediate exponent are indivisible by $2^t$, by the order calculation. This proves reachability.

If there are no low bases, some odd base must be simple. Otherwise the odd abundance is bounded by $\prod_{m\ge3}(1-m^{-2})^{-1}=3/2$, by telescoping. Since $a\ge2$, the binary abundance is at most $5/4$, giving a total less than 2. A high simple base has the required exponent one.

There is a quantitative version. Write $P$ for the product of the exact components at high bases with $2^t\nmid e_p$, $D$ for the product at low bases with $2^t\mid e_p$, and $k$ for the number of odd bases with $2^t\mid e_p$. Then
$$
           P \ \ge\ \frac{2^a+1}{2^k}\,D
                     \prod_{2^t\mid e_p}(1+p^{-e_p}).
$$
Indeed all demand at low bases divides the product of the odd increments with $2^t\nmid e_p$ after removing their powers of 2. The removed binary valuation is $a+1-k$, since the other $k$ increments each have binary valuation one. Cancel the low components of exponent indivisible by $2^t$, then use $\prod_{p>2}(1+p^{-e_p})=2/(1+2^{-a})$. In particular, if $k_H$ counts just the high bases with $2^t\mid e_p$, then $2^a+1\le 2^{k_H}P$. Every low base with $2^t\mid e_p$ has $p^{e_p}\ge2$, canceling its factor of two in the denominator. Fixing upper bounds on $k_H$ and $P$ therefore bounds $a$ and gives finiteness by the site's bounded-exponent theorem; all low prime powers remain unrestricted. If $P<2^{a/2}$ there must be more than $a/2$ distinct primes $1\bmod2^{t+1}$ with exponent divisible by $2^t$.

For $t=1$ this bounds the product of the odd-exponent components at bases $1\bmod4$, even in the presence of arbitrarily many even exponents.

## Repeated components in the four-simple branch

Outside the four listed solutions, the team forces exactly $3,5,7,13$ as the simple primes, even $a$, and $11^2\parallel n$. The odd parts of the four simple increments are $1,3,1,7$. Thus no simple vertex supplies a repeated one. Every other odd-exponent base is $1\bmod3$, since the increment $5+1$ already uses the only copy of 3. Apply the same low-ancestor argument to repeated bases with $t=1$. It gives a repeated $1\bmod4$ source at odd exponent, necessarily $1\bmod12$. The proof applies to $q=11$ and to every other repeated $3\bmod4$ base. Direct substitution verifies the four known solutions under the stated parity condition.

If just one repeated base $r$ has odd exponent $e$, then $r=1\bmod24$ and
$$
      \prod_{\substack{q\ {\rm repeated}\\q=3\bmod4}}q^{e_q}
                      \quad\mid\quad (r^e+1)/2 .
$$
Indeed no even exponent can supply any such $q$, and the four simple shifts have been accounted for. Each $e_q$ in this product is even. Every prime $3\bmod4$ in the odd part of $r^e+1$ occurs in that product: the simple bases 3 and 7 have been fully supplied already. Therefore this odd part is $1\bmod4$. As $r=1\bmod4$, it equals $(r^e+1)/2$, which gives $r^e=1\bmod8$ and hence $r=1\bmod8$ by oddness of $e$. The previously established $r=1\bmod3$ gives the claim. With exactly five exact squares, $11^2,19^2,31^2$ are all compulsory, so $r^e\ge 83{,}954{,}881$ in this single-donor case. [Five-square support proof](five-square-supports.md)

The residue condition concerns the *origin* of a supply path. The prime directly supplying 11 can itself be $7\bmod12$. The argument gives no bound on $a$ for families in which the required sources are present.
