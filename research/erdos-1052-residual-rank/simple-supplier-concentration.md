# How many simple components can supply one odd prime?

For an odd prime $q$ let $d_q(n)$ count **simple odd prime factors** $p$ of a unitary perfect number $n$ for which $q\mid p+1$. Each spends one unit of $v_q(n)$. Write $a=v_2(n)$. This note allows arbitrary odd exponents and places no restriction on the largest prime. [Exact valuation identity](SuccessorPayments.lean)

Fix $\eta>0$ and let $W(q)$ be a positive nondecreasing function agreeing, for sufficiently large $q$, with
$$
 W(q)=\exp\!\left(\exp\!\left(\frac{\log q}{(\log\log q)^{1+\eta}}\right)\right).
$$
One can take the running maximum of this expression for $q\ge 3$, enlarged to at least one. Put $D=\max(\{1\}\cup\{d_q(n)/W(q):q\text{ an odd prime}\})$.

* For every fixed $r$, there are constants $A_r,C_r$ such that if $a>A_r$, the $r$th smallest **full odd prime power** of $n$ exists and is at most $C_r D$. In particular, a uniform bound on $d_q(n)/W(q)$ forces arbitrarily many bounded full components as $a$ grows. A family with that bound and a fixed upper bound on the number of full odd components shared by any two distinct members is finite.
* Suppose a fixed finite collection of exact odd components persists, has abundance $A$ (the product of its $1+1/x$), and the least other full odd power $L$ tends to infinity along a sequence with $a\to\infty$. Then $A<2$, $D\to\infty$ and $\limsup \log L/\log D\le A/2$. If a fixed finite set $Q$ of odd primes has $\sum_{q\in Q} d_q(n)=o(L)$, this bound improves to $(A/2)^{1/\delta_Q}$, where $\delta_Q=\prod_{q\in Q}(1-1/(q-1))$. In particular it is zero if each fixed $q$ has $d_q(n)=o(L)$. For an empty fixed collection and $3\nmid n$ the bound is $1/4$.
* If at most $k$ odd prime factors are simple, then for every $s$, all sufficiently large $a$ force at least $s$ **repeated** full odd powers in a bounded interval depending only on $k,s$. Consequently the same class is finite if, outside at most $s-1$ exceptions, all repeated full powers are at least $f(a)$ for a fixed $f(a)\to\infty$. This also holds if they are at least $f(m)$, where $m$ is the number of repeated odd primes. If $m$ stays bounded, apply the bounded-component conclusion with more than $k+m$ components. The conclusion uses no spacing or product condition on the repeated primes.

The earlier polynomial-valuation estimate controls the tail for a fixed family. Here only simple suppliers are counted, the allowed growth is larger, and $D$ is retained when comparing *individual* solutions. [Previous estimate](outside-prime-growth.md)

## Two sieve levels

Here is the estimate used in both the full-component and the shared-prime applications. Let $B$ be an exceptional set of at most $m$ odd primes. For $3\le y\le t^{1/4}$, the number of primes $p\in[t,2t)$ for which no odd $q\le y$ outside $B$ divides $p+1$ satisfies
$$
 S(t,y,B)\ll 2^m\frac{t}{\log t\log y}.
$$
Indeed, for every odd prime up to $\sqrt t$ the residue zero is prohibited. For $q\le y$ outside $B$ the residue $-1$ is also prohibited. Use the arithmetic large sieve, with moduli through $\sqrt t$. Its numerator is $O(t)$. In its denominator each squarefree odd $d\le\sqrt t$ contributes at least $2^{-m}2^{\omega_{\le y}(d)}/d$. Here $\omega_{\le y}$ counts the distinct prime divisors at most $y$. This follows directly from the factors $\nu(q)/(q-\nu(q))$ for one or two prohibited residues. [Montgomery and Vaughan, Corollary 1 and the bound following it](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

To bound that sum below, form $d=ij$ with $i\le t^{1/4}$ and $j\le y$, both odd and squarefree and mutually coprime. Their multiplicity is at most $2^{\omega_{\le y}(d)}$. Under independent harmonic weights on the odd integers in the two intervals, the chance of $q^2\mid i$, $q^2\mid j$ or $q\mid\gcd(i,j)$ is at most $3/q^2$ for an odd prime $q$. This uses $\sum_{q\mid i}1/i\le (1/q)\sum_{i\text{ odd}}1/i$ in the same interval starting at one. The sum of $1/q^2$ over odd primes is less than $1/4$, by comparison with the telescoping sum of $1/(j^2-1)$ over odd $j\ge3$. Thus at least one fourth of the harmonic weight survives. The two full harmonic sums have product $\gg\log t\log y$. This proves the estimate uniformly in $B$.

## A tail controlled by the actual suppliers

More generally take any subset $\mathcal P$ of the simple odd components and count suppliers $d_q$ only in this subset and only at $q\notin B$. Define $D$ using those counts. For $t=Du$ with $u$ large, take
$$
 \log y=c\log\log u\,(\log\log\log u)^{1+\eta}
$$
with a sufficiently small fixed $c>0$. Then $3\le y\le t^{1/4}$ and $yW(y)\le\sqrt u$. Indeed $\log y/(\log\log y)^{1+\eta}\sim c\log\log u$, and both $\log y$ and $\log W(y)$ are $o(\log u)$ for $c<1$. At most $DyW(y)$ members of $\mathcal P$ in this interval use a nonexceptional prime $q\le y$ in $p+1$. The other primes are counted by the two-level sieve. Summing the reciprocal weights over the intervals starting at $DU,2DU,4DU,\ldots$ gives, as $U\to\infty$,
$$
 \sum_{p\in\mathcal P,\ p\ge DU}\frac1p
 \ll_{m,\eta} U^{-1/2}+(\log\log\log U)^{-\eta}.
$$
For the sieve term compare the geometric-scale sum with the integral of $dv/[v\log v\log\log v(\log\log\log v)^{1+\eta}]$ starting at $U$, using $\log t\ge\log u$. The constants are uniform in $D$, the prime set and $n$. Repeated powers larger than $T$ have total reciprocal $O(T^{-1/2})$: bases above $\sqrt T$ cost at most $\sum_{j>\sqrt T}j^{-2}$, and each smaller base costs at most $1/T$.

For fixed $r$, the products of at most $r-1$ factors $1+1/x$, $x\ge3$ odd, have a positive gap from two. This follows by extracting each of the finitely many $x$ along a hypothetical convergent sequence as constant or tending to infinity. A limiting finite product with at least two factors has numerator divisible by four and odd denominator, and a product with at most one factor is less than two. Uniform smallness of the abundance above $C_rD$ for large $C_r$, and of the binary contribution for large $a$, now proves the first conclusion. Pigeonholing the possible bounded components gives the pairwise statement, using the event's finiteness at each bounded $a$. In the bounded-simple-count case $D\le\max(1,k)$, and at most $k$ of any $k+s$ bounded components are simple. [Bounded binary exponent reduction](https://lefttosolve.com/p/Erdos1052.erdos_1052)

For the logarithmic assertion use the same tail with $T=D\exp(\sqrt{\log D})$; $D$ must tend to infinity by the bounded-component conclusion. The components at least $L$ have log abundance tending to $\log(2/A)>0$. The repeated powers give $o(1)$. The prime reciprocal sum between $L$ and $T$ is at most $\log\log T-\log\log L+o(1)$ when $L\le T$; $L>T$ is impossible eventually by the tail estimate. For the improvement using $Q$, the primes whose successors use a member of $Q$ contribute at most $\sum_{q\in Q}d_q/L=o(1)$. The remaining primes lie in a union of fixed reduced residue classes of fraction $\delta_Q$. Mertens' theorem in fixed progressions bounds their reciprocal sum in the interval by $\delta_Q(\log\log T-\log\log L)+o(1)$. This proves both logarithmic bounds. Exhausting all odd primes makes $\delta_Q\to0$. [Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

The finite-product obstruction is proved in Lean as `finite_odd_gap`. The analytic estimates above are written proofs. [Lean source](SupplierConcentration.lean) · [Finite arithmetic controls](supplier_weight_controls.py)
