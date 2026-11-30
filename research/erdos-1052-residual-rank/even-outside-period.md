# The shortest even period outside the binary seed

Let $n$ be unitary perfect and write $a=v_2(n)$. An outside prime is an odd prime divisor of $n$ that does not divide $2^a+1$. Say that a positive integer $m$ is a common period when every outside prime divides $2^m-1$. Equivalently, the multiplicative order of 2 at each outside prime divides $m$.

**Every even common period is at least $a$. Equality occurs exactly for $n=60$ with period 2 and $n=87{,}360$ with period 6.** This includes all unitary perfect numbers, with every binary exponent and any number of outside primes. For 60 the only outside prime is 3, of order 2. For 87,360 the outside primes are 3 and 7, of orders 2 and 3.

For every fixed $\varepsilon>0$, only finitely many unitary perfect numbers can have an even common period at most $(2-\varepsilon)a$. For example, the gap between $a$ and the least even period must grow along any infinite sequence of distinct solutions. The problem of whether such a sequence exists remains open. [Lean classification](EvenPeriodClassification.lean) · [Lean finiteness theorem](EvenPeriodFiniteness.lean) · [Independent arithmetic replay](even_outside_period.py)

Every positive common period $m$, including an odd one, satisfies $2m>a$. Otherwise $2m$ would be one of the two even equality cases. The proposed half-period would be 1 at 60 or 3 at 87,360. Both have the outside prime 3, whose order is 2. In particular no positive proper divisor of $a$ is a common period.

## Valuation bound

Let $w(p)=v_2(p^{v_p(n)}+1)$ and $\gamma(z)=1$ if $z$ is even, $2$ otherwise. For a prime $p\mid 2^z+1$, the team showed $w(p)\le2$. When $z$ is even, $-1$ is a square modulo $p$, so $p$ is $1\bmod 4$ and $w(p)=1$. For any set of odd primes whose orders divide $u>0$, the total of $w(p)$ is at most $u$. The exact binary balance is $\sum w(p)=a+1$. [Team lemma on the seed weight](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.H1.R2.H2.R3.lean#L2500) · [Divisor weight bound](OrderBinaryBudget.lean)

If $2u$ is an even common period, every odd prime divisor of $n$ belongs to one of three sets. The primes divide $2^u-1$, $2^u+1$, or the seed $2^a+1$. Assign each prime to its first applicable set and apply the preceding bounds. This gives
$$
a+1\ \le\ u+\gamma(u)\omega(2^u+1)+\gamma(a)\omega(2^a+1).
$$

## Why a short even period leaves only nine cases

For each odd prime $p<256$ put $c(p)=8-\lfloor\log_2p\rfloor$. For each $z>0$ put $C(z)=\sum_{p<256,\ p\mid 2^z+1}c(p)$, over odd primes. Summing over all small primes gives 119. Multiplying $256\le p2^{c(p)}$ over the seed primes, with $c(p)=0$ for $p\ge256$, gives
$$
8\omega(2^z+1)\le z+C(z).
$$
Suppose $2u\le a$. Multiplying the valuation bound by eight, using $\gamma\le2$ and $C\le119$, gives $6a+8\le10u+476$. Thus $a\le468$. The largest $C(z)$ for $1\le z\le468$ is 25, reducing the bound further to $a\le92$. Testing the valuation bound with $\omega(2^z+1)\le\lfloor(z+C(z))/8\rfloor$ leaves the following nine pairs. The replay uses integer powers, exact fractions and trial division.

| Binary exponent $a$ | Even common period $2u$ | Permitted odd primes | Maximum odd abundancy | Required odd abundancy |
| ---: | ---: | --- | ---: | ---: |
| 2 | 2 | 3, 5 | $8/5$ | $8/5$ |
| 3 | 2 | 3 | $4/3$ | $16/9$ |
| 5 | 2 | 3, 11 | $16/11$ | $64/33$ |
| 5 | 4 | 3, 5, 11 | $96/55$ | $64/33$ |
| 6 | 6 | 3, 5, 7, 13 | $128/65$ | $128/65$ |
| 7 | 6 | 3, 7, 43 | $1408/903$ | $256/129$ |
| 10 | 10 | 3, 5, 11, 31, 41 | $129024/69905$ | $2048/1025$ |
| 11 | 10 | 3, 11, 31, 683 | $350208/232903$ | $4096/2049$ |
| 15 | 14 | 3, 11, 43, 127, 331 | $2719744/1807591$ | $65536/32769$ |

In every row the maximal odd abundancy is attained only by taking every permitted odd prime once. It falls short in seven rows. Multiplying the prime powers in the other two rows gives 60 and 87,360. Both satisfy the required period. When $a$ is even and every prime order divides $2a$, each outside prime divides $2^a-1$ by the difference of squares. The period $a$ itself then gives the [earlier two-number classification](outside-order-budget.md).

## Odd and even orders for unrestricted solutions

A second inequality applies even when the outside primes have no short common period. Write $A_o$ for the sum of the **distinct odd** multiplicative orders outside the seed, and $A_e$ for the sum of the **distinct even** orders there. For every positive integer $k$,
$$
k(a+1)\ \le\ k\left(2\omega(2^a+1)+A_o\right)+2\left(k2^k+A_e\right).
$$
The theorem covers every unitary perfect number. Its proof counts each distinct order once, even when many primes have that order. [Lean theorem on odd and even orders](OutsideOrderParity.lean)

At any odd order $d$, the corresponding primes divide $2^d-1$ and together supply at most $d$ to the binary valuation. At an even order $d=2h$, a prime of that order divides $2^h+1$, so it supplies at most two. Write $H$ for the number of outside primes of even order. At most $2^k$ of them are smaller than $2^k$. The product of the larger ones is at most $\prod_{d\ {\rm even}}(2^d-1)<2^{A_e}$ when at least one even order occurs. Therefore $kH\le k2^k+A_e$. Combining these bounds with the seed estimate proves the inequality.

For a fixed $\delta>0$, suppose $A_o\le(1-\delta)a$. Along any sequence of such unitary perfect numbers with $a\to\infty$ the inequality forces
$$
A_e\ \ge\ \left(\frac{\delta}{2}-o(1)\right)a\log_2 a .
$$
To see this, choose $k=\lfloor\log_2 a-2\log_2\log_2 a\rfloor$. Then $2^k=o(a)$, $k/\log_2a\to1$, and the seed count is $o(a)$. In particular, for fixed $C$ and $\delta>0$ there are only finitely many solutions satisfying both $A_o\le(1-\delta)a$ and $A_e\le Ca$. For any hypothetical infinite family with a linear bound on $A_e$, $\liminf A_o/a\ge1$. The asymptotic statements follow from the integer inequality and the team's bounded-prime-count theorem.

## Finiteness below twice the binary exponent

For every fixed $k>0$ the same small-prime count gives $k\omega(2^z+1)\le z+C_k$, where $C_k$ depends only on $k$. In particular the count is $o(z)$ as $z\to\infty$. Uniformly for $u\le a$, both prime-count contributions in the valuation bound are $o(a)$ as $a\to\infty$. Therefore $u\ge(1-o(1))a$. A bound on $a$ also bounds the number of odd prime bases since each contributes at least one to the sum $a+1$. The team's bounded-prime-count theorem then gives finiteness. [Team theorem on bounded prime count](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.lean#L264)
