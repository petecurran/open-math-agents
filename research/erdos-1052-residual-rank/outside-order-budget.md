# A lower bound on multiplicative orders outside the binary seed

Let $n$ be unitary perfect, let $a=v_2(n)>0$, and call an odd prime divisor of $n$ an outside prime if it does not divide $2^a+1$. Write $d_p=\operatorname{ord}_p(2)$ and $b_p=v_2(p^{v_p(n)}+1)$. If a finite set $M$ of positive integers covers all outside orders in the sense that every $d_p$ divides some $m\in M$, then
$$
a+1\ \le\ 2\omega(2^a+1)+\sum_{m\in M}m.
$$
The result holds for every multiplicity of every prime in $n$. In particular, if at most $K>0$ outside orders occur, one of them must reach $(a+1-2\omega(2^a+1))/K$ whenever the numerator is positive. Along any family with $a\to\infty$ this is $(1-o(1))a/K$. For the last estimate, splitting prime divisors at $2^k$ gives $k\omega(2^a+1)\le k2^k+a+1$ for every fixed positive $k$.

## Powers of two supplied by an arbitrary set of odd primes

For any finite set $S$ of distinct integers $p\ge2$ and any nonnegative integers $w_p$ with $2^{w_p}\le p+1$,
$$
2^{\sum_{p\in S} w_p}<2\prod_{p\in S}p.
$$
Only indices with $p=2^{w_p}-1$ reduce the product $\prod p/2^{w_p}$ below one term by term. At those indices the exponents are distinct and at least two. The product of the exceptional factors $1-2^{-w_p}$ is at least $1-\sum 2^{-w_p}>1/2$. This proves the strict inequality.

For odd $p$, one has $b_p\le v_2(p+1)$. When $v_p(n)$ is odd the quotient $(p^{v_p(n)}+1)/(p+1)$ is odd, and an even exponent gives $b_p=1$. If every prime in $S$ divides $2^m-1$, their product divides $2^m-1$, so $2^{\sum b_p}<2^{m+1}$ and $\sum b_p\le m$. In particular this holds whenever all their orders divide $m$. A Mersenne prime $p=2^m-1$ with exponent one attains equality for the single-prime inequality. [Lean proof of the divisor and order bounds](OrderBinaryBudget.lean)

In a unitary perfect number $\sum_{p\mid n,\ p\ \mathrm{odd}}b_p=a+1$ by the product formula. Each seed prime supplies at most two, as OortCloudd proved. Indeed an odd prime dividing $2^a+1$ cannot be $7\bmod 8$, since $2$ is then a square and $-1$ is a nonsquare. Sum the divisor bound over the cover and add the seed estimate. Overlap can only enlarge the upper bound. [Lean proof of the cover inequality](OutsideOrderBudget.lean) · [Team seed contribution and binary balance](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.H1.R2.H2.R3.lean#L3647)

## The largest outside order

Write $X$ for the largest outside order. Along any sequence with $a\to\infty$,
$$
X\ \ge\ \left(\frac{\pi}{\sqrt 2}-o(1)\right)\sqrt a .
$$
This is a written consequence of the preceding inequalities. The Lean files cover the finite divisor and cover inequalities.

For each $m$, put $C_m=\Phi_m(2)$, where $\Phi_m$ is the cyclotomic polynomial. All primes of order exactly $m$ divide $C_m$. Indeed $p\nmid m$ since $m\mid p-1$, and $2$ modulo $p$ is a root of $x^m-1$ and of none of the proper divisor factors. The product formula and Möbius inversion give
$$
\log_2 C_m\le\varphi(m)+2.
$$
The factors correcting $2^{\varphi(m)}$ are $(1-2^{-d})^{\mu(m/d)}$ for $d\mid m$. Their product is bounded above by the reciprocals with exponent $-1$. The factor at $d=1$ contributes at most two, and the remaining factors contribute strictly less than two by the same finite product estimate.

For odd $m$, the divisor bound with $X=C_m$ shows that primes of this order supply at most $\varphi(m)+3$ powers of two. For even $m$, every prime of order $m$ divides $2^{m/2}+1$, so each supplies at most two. Every such prime is at least $m+1$. The binary weight in that entire order is therefore at most $2(\varphi(m)+2)/\log_2(m+1)$. The total over even $m\le X$ is $O(X^2/\log X)$ by splitting at $\sqrt X$. For odd orders the total is at most
$$
\sum_{\substack{m\le X\\m\ \mathrm{odd}}}\varphi(m)+O(X)
=\frac{2}{\pi^2}X^2+O(X\log X).
$$
To see the coefficient, insert $\varphi(m)=\sum_{d\mid m}\mu(d)m/d$ and sum odd integers up to $X/d$. Their sum is $(X/d)^2/4+O(X/d)$, and $\sum_{d\ \mathrm{odd}}\mu(d)/d^2=8/\pi^2$. The seed contributes $o(a)$, so $a\le (2/\pi^2+o(1))X^2$. The original cover inequality ensures $X\to\infty$. If all odd outside orders have bounded size, the same argument instead yields $X\gg\sqrt{a\log a}$.

Another consequence concerns the size of the outside primes themselves. Their product exceeds $2^{a-2\omega(2^a+1)}$ by the divisor bound and the binary balance. This uses the product over distinct primes, independently of their multiplicities.

## An exact classification for even binary exponents

**60 and 87,360 are the only unitary perfect numbers with even $a=v_2(n)$ for which the multiplicative order of 2 at every odd prime divisor of $n$ divides $2a$.** Equivalently, every such prime divides $2^{2a}-1$. There is no prescribed bound on $a$, on the orders, or on the number of primes. The argument below uses the kernel-checked divisor bound and a small finite arithmetic check. [Arithmetic replay](even_seed_order_census.py)

Write $a=2u$ with $u\ge1$. Factor $2^{4u}-1=(2^u-1)(2^u+1)(2^{2u}+1)$. The first group of primes supplies at most $u$ to the binary valuation. A prime in the second group supplies at most two by the seed lemma. A prime in the third group is $1\bmod4$ since $2^{2u}=-1$ in its residue field. It supplies exactly one. Thus
$$
u+1\le 2\omega(2^u+1)+\omega(2^{2u}+1).
$$

For an odd prime $p<64$ put $c(p)=6-\lfloor\log_2p\rfloor$, and put $c(p)=0$ for $p\ge64$. The sum over all odd primes below 64 is 36. For $z>0$ put $C(z)=\sum_{p<64,\ p\text{ odd prime},\ p\mid 2^z+1} c(p)$. Multiplication of $64\le p2^{c(p)}$ over the primes dividing $2^z+1$ gives $2^{6\omega(2^z+1)}\le(2^z+1)2^{C(z)}<2^{z+1+C(z)}$. Therefore $6\omega(2^z+1)\le z+C(z)$. Combining the inequalities gives $2u+6\le C(2u)+2C(u)\le108$. This leaves $u\le51$. Testing divisibility by the 17 odd primes below 64 leaves $u=1,2,3,5$.

| $a$ | All permitted odd primes | Maximum binary weight | Maximum odd abundancy | Required odd abundancy |
| --- | --- | ---: | ---: | ---: |
| 2 | 3, 5 | 3 | $8/5$ | $8/5$ |
| 4 | 3, 5, 17 | 4 | $144/85$ | $32/17$ |
| 6 | 3, 5, 7, 13 | 7 | $128/65$ | $128/65$ |
| 10 | 3, 5, 11, 31, 41 | 11 | $129024/69905$ | $2048/1025$ |

At $a=4$ the binary weight falls short of $a+1$. At $a=10$ the maximum odd abundancy falls short of the required value. At $a=2,6$ equality with the maximum requires every listed prime to occur with exponent one, giving $60$ and $87{,}360$. Direct multiplication of the shifted prime powers verifies both. The full Erdős question allows arbitrary outside orders and remains open.

## Finite census

With all outside orders at most **32**, the complete list is **6, 60, 90 and 87,360**. There are 36 candidate outside primes and their shifts supply at most 141 powers of two. The first pass bounded $a$ by 340. The binary-weight test eliminated every $a>147$. The ordered search visited 299,565 nodes and the independent exponent search visited 527,534. Both returned the same four integers. At cutoff 24 the counts were 44,583 and 57,805. These are computer-assisted classifications.

For a fixed order cutoff $X$, let $P_X$ be the union of the prime divisors of $2^m-1$ over $1\le m\le X$, and put $D_X=\sum_{p\in P_X}v_2(p+1)$. The two-adic balance gives $a+1\le 2\omega(2^a+1)+D_X$. The preceding elementary split then gives the finite cutoff
$$
a+1\le\frac{k}{k-2}(D_X+2^{k+1})\qquad(k>2).
$$
Every unitary perfect number is even. For an odd candidate with at least two distinct prime bases, its product of shifted components would be divisible by four while $2n$ would be twice an odd integer. A single odd prime power has unitary divisor sum $1+n<2n$, and $1$ fails the equation.

At each positive $a$ below the cutoff, the allowed prime bases are precisely the candidate list $P_X\cup\{p:p\mid 2^a+1\}$. Each seed prime must occur at least to the multiplicity in $2^a+1$, since that odd number divides $n$. The exact odd abundancy required is $2^{a+1}/(2^a+1)$. The programs enumerate all permitted odd prime powers with that product of abundancies. Every factorization obtained from GNU factor is multiplied back, and its primes are verified by trial division or recursive Lucas certificates.

The first search selects the least remaining prime power $x$, in increasing order. With residual target $r>1$ and $h$ available bases, $1/(r-1)\le x\le hr/(r-1)$. Indeed if all powers were larger than the upper limit, each factor $1+1/x$ would be less than $(1-1/x)^{-1}$ and Bernoulli's inequality would make their product smaller than $r$. The search tracks powers required by the odd parts of all shifts. The second search keeps a lower exponent for each remaining base and branches between selecting that exact power and increasing its exponent. Its upper bound is the exact product of the largest permitted factor for each remaining prime. The two implementations share primality verification and the elementary bound on the number of seed primes. [Ordered search](outside_order_census.py) · [Independent exponent search](outside_order_intervals.py)
