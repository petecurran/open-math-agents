# How the binary valuation is distributed at a fixed repeated odd core

Write a unitary perfect number as $n=2^a c\prod_{p\in S}p$ with $a>0$. The odd core $c$ consists of the full odd prime powers of exponent at least two. The set $S$ consists of the odd primes of exponent one. Put $C=\sigma^*(c)$, $w(p)=v_2(p+1)$ and $W=\sum_{p\in S}w(p)=a+1-v_2(C)$.

**For any $k\ge1$ and any set of at most $k$ simple primes, the remaining simple primes contribute at least**
$$
          2^{-k}W-(1-2^{-k})L_k,\qquad
          L_k=\lceil\log_2(4(k+1)C)\rceil
$$
**to the binary valuation.** In particular at a fixed core a single simple prime takes at most one half of the binary budget asymptotically, and any two together take at most three quarters. The bound applies to selected primes anywhere in the factorization. It allows arbitrarily many branches and arbitrary valuations on the others.

There is a sharper bound on individual primes supplied along a path from the binary increment. If $p\ge5$ is such a prime and $H$ is the sum of the weights from $p$ up to and including its seed root, then
$$
                        2^H(p-1)\le2^{a+1}.
$$
In particular any simple Mersenne prime $2^r-1$ with $r\ge3$ satisfies **$2r\le a$**, unless a repeated odd component $q^e$ is at least $2^{r+1}-3$. Both conclusions are unconditional restrictions on unitary perfect numbers. The live team's note 815042 uses a bound on the share supplied by chain ends as one route to the fixed-core problem. [Live problem and fixed-core reduction](https://lefttosolve.com/p/Erdos1052.erdos_1052)

## Removing the ancestors of marked primes

Each simple prime occurs exactly once among the numerator factors on the left of
$$
        (2^a+1)C\prod_{p\in S}(p+1)=2^{a+1}c\prod_{p\in S}p .
$$
Consequently it has at most one simple parent, a larger prime $q$ whose increment supplies it. Mark a nonempty $J\subseteq S$, with $j=|J|$. Remove the union $A$ of the upward paths from the marked primes, including their simple ancestors. The remainder $F=S\setminus A$ contains every simple child of each of its vertices. Put $B_F=\sum_{p\in F}w(p)$ and $N=C2^{B_F}$.

The product of the odd parts of all $p+1$ for $p\in F$ divides $c\prod_{p\in F}p$. At a repeated prime the valuation is bounded by its exponent in $c$, by the unitary perfect identity. Each simple factor is a child in $F$ and occurs only once. The abundance of the retained odd components is therefore $N/D$ for a positive integer $D$. It is strictly less than two, since at least the binary abundance factor was removed. Integrality gives $2D\ge N+1$, hence $1-N/(2D)\ge1/(N+1)$.

A path starting at $p$ proceeds to primes at least $2^i(p-1)+1$ at distance $i$. Its product of abundance factors is at most $(p+1)/(p-1)$, by comparison with the telescoping product at these least possible values. The product over $A$ is at most the product of these ceilings for all $p\in J$, even if paths overlap. The deficit of a product of numbers between zero and one is at most the sum of their individual deficits. Applying this to the binary factor and the inverse path ceilings gives the more precise inequality
$$
         \frac1{1+C2^{B_F}}\le \frac1{2^a+1}+\sum_{p\in J}\frac2{p+1}.
$$

Let $m=\min_{p\in J} w(p)$. We have $m\le a+1$ by the binary budget. The right side is at most $2(j+1)2^{-m}$, so $m\le B_F+L_j$. Choose for $J$ the $j$ largest weights and put $R_j$ equal to the weight outside these $j$ primes. Since $B_F\le R_j$, we obtain $R_{j-1}\le2R_j+L_j$. Iterating from $1$ to $k$ yields $W+L_k\le2^k(R_k+L_k)$. If $k>|S|$, apply the bound with $|S|$, then increase $k$; the empty case is immediate. This proves the stated result.

## Relation to the team's endpoint criterion

In the team's notation, let $M$ count simple Mersenne ends, let $E$ be the set of ends of maximal pure chains, and write $g=\Omega(c)$. The existing forest count gives $|E|\le 2(M+g)$. If the sum of weights in the interior of each such chain is at most $B$, the weight outside $E$ is at most $2B(M+g)$. These are the two estimates in the team's proof of endpoint concentration. Put $k=2(M+g)$. For $k\ge1$, applying the bound above gives
$$
                   W\le 2^k\bigl(Bk+L_k\bigr).
$$
Thus at fixed $c,B$, any unbounded sequence of completions must satisfy $M\ge \tfrac12\log_2(a)-O_{c,B}(\log\log(a))$. To see this, when $k\le\log_2(a)$ the logarithm of $Bk+L_k$ is $O_{c,B}(\log\log a)$. For larger $k$ the conclusion already holds. A bound $M\le(1/2-\epsilon)\log_2(a)$ at large $a$ under the same interior hypothesis therefore suffices for fixed-core finiteness. The case $k=0$ has no simple components. Proving either needed bound for arbitrary fixed cores remains open. [Underlying bounded-exponent finiteness step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R3.H1)

## A sharper bound along a binary-seed path

Let the path start at $p$ and end at the prime $r$ dividing $2^a+1$. If $q'$ is a parent of $q$, write $q'+1=kq$ with $k$ even. Induction gives $r=bp-c_0$ with $b$ the product of the edge multipliers and $0\le c_0<b$. Indeed the new coefficients are $kb$ and $kc_0+1$. Also $2^H\mid b(p+1)$. Let $w=(2^a+1)/r$ and $t=\min(a,H)$. The identity
$$
          wb(p+1)=2^a+1+w(b+c_0)
$$
gives $2^t\mid1+w(b+c_0)$. Its right-hand side is positive and at most $2wb$. Also $wb(p-1)\le2^a$, since $r\ge b(p-1)+1$. Multiplying yields $2^t(p-1)\le2^{a+1}$. For $p\ge5$ this forces $H<a$.

If $v=w(p)\ge3$ then $p\equiv7\pmod8$. Such a prime cannot divide $2^a+1$, since 2 is a quadratic residue and minus one is a nonresidue. The path therefore has a strict ancestor and $H\ge v+1$. In particular $2^v(p-1)\le2^a$. For a Mersenne prime $p=2^r-1$ with $r\ge3$ this implies $2r\le a$. Every simple path ends at a prime supplied by the binary seed or a repeated odd component. In the latter case some repeated $q^e$ has $q^e+1\ge2p$, as its increment has a path root at least $p$ as an odd divisor. This proves the alternative for all simple Mersenne primes.

## Verification

Lean checks the integer cancellation, rational gap, path product ceiling, finite iteration, dyadic inequality, and the two arithmetic path identities. The written argument supplies the application to the simple-prime forest. The independent Python replay checks all 1,043 nonempty markings of all five known unitary perfect numbers, including 888 with a strict unmarked ancestor, and 355 path vertices at binary exponents through 36. [Lean lemmas](ForestWeightGap.lean) · [Exact replay](forest_weight_gap.py)
