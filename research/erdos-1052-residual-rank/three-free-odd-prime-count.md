# At least 1,102 odd prime factors if three is absent

If a unitary perfect number $n$ is coprime to three, it has **at least 1,102 distinct odd prime divisors**, its binary exponent $a=v_2(n)$ is at least 1,102, and $n>10^{4504}$. The proof is a finite comparison of rational numbers valid for arbitrary prime powers. Frei's earlier bound, reported in the OEIS, is 144 odd primes, $a\ge144$ and $n>10^{440}$. The argument below is self-contained. [Frei, *Über unitar perfekte Zahlen*, pp. 95–96](https://www.e-periodica.ch/digbib/view?pid=edm-001:1978:33#105) · [OEIS A002827](https://oeis.org/A002827) · [Exact checker](three_free_odd_count.py)

Let the components be the full prime powers in $n$. Their abundances $1+1/x$ multiply to two. Because no component or successor $x+1$ can be divisible by three, every component is one modulo three. The binary exponent $a$ is even and each odd component belongs to $1\bmod6$. If there are $k$ odd components then the product of all $k+1$ successors is $2n\equiv-1\pmod3$. Thus $k$ is even. Each odd component contributes a factor of two to that product, so $k\le a+1$ and in fact $k\le a$. For the even exponents $2\le a<48$, the first $a+1$ possible integers $6j+1$ already give a strict upper bound below two after including the binary factor. In all later cases we use $1+2^{-48}$ as an upper bound for the binary factor.

## Four prime exponents constrain every other component

Distinguish the four primes $Q=\{5,7,13,19\}$. Split the exponent at 5 into zero, two, even from four through eight, or at least ten. At each other distinguished prime use zero, one, two, three through six, or at least seven. There are 500 cases. In each case compute the known contributions $b_q$ to the exponent of $q$ from the successors of distinguished components whose nonzero exponent has been specified exactly. For example, when $13$ occurs just once, $13+1$ already supplies one copy of 7. If $b_q$ exceeds a finite upper limit $u_q$ on $v_q(n)$, discard the case.

At each $q$ choose a rational $\lambda_q\ge1$, taking one whenever the exponent has no finite upper limit. For an ordinary prime $p\notin Q$, use the upper bound
$$
 m_p=\max\left\{1+p^{-2},\quad
     \frac{1+p^{-1}}{\prod_{q\in Q:\ q\mid p+1}\lambda_q}\right\}
$$
when $p\equiv1\pmod3$. Use just $1+p^{-2}$ when $p\equiv2\pmod3$, since its exponent must be even. For an even exponent the first option suffices. For an odd exponent each $q\mid p+1$ divides $p^{v_p(n)}+1$, so the abundance is at most $m_p$ times the indicated product of multipliers. The number of these occurrences at $q$ is at most $u_q-b_q$, by the unitary product identity. Thus multiplying by $\prod_q\lambda_q^{u_q-b_q}$ pays for every multiplier removed. Primes with unrestricted exponents have multiplier one and contribute no such factor.

The checker uses $801/800$ on the finite intervals of width greater than zero. At tracked exponents fixed to zero, one or two it uses $221/220$ for 13 and $81/80$ for the other primes. These are simply explicit choices giving strict inequalities. Each present distinguished base also contributes at most $1+q^{-l_q}$ where $l_q$ is the least exponent in its case.

## Exact comparison and size

Suppose $k\le1100$. Subtract the number of present distinguished primes to obtain the maximum number of ordinary prime factors. Bound their total contribution by the product of that many largest $m_p$. The program sieves odd primes up to 80,000 and rounds each $m_p$ **up** to the next multiple of $10^{-10}$, permitting equality. For every multiplier choice the 1,100th largest rounded weight is at least the rounded bound $1+1/80001$ for every omitted prime. Thus the truncation covers primes of arbitrary size. The final products and comparisons are exact integers or rationals.

Known successors rule out 113 of the 500 exponent cases. In each of the other 387 cases the full upper bound on abundance is below two. Their maximum is less than $1.995662$. Hence $k>1100$ and parity gives $k\ge1102$. To get the size bound, take the 1,102 smallest admissible full powers at distinct odd bases, using $p$ for $p\equiv1\pmod3$ and $p^2$ for $p\equiv2\pmod3$. Their product times $2^{1102}$ exceeds $10^{4504}$. The largest selected power is less than the sieve limit, which certifies this last finite comparison too.

Separately, the forest of exact components forces at least nine odd primes to divide two different successors in this class. Both conclusions hold with no imposed limit on the number itself. [Shared-prime result](three-free-shared-primes.md)

~~~sh
python3 three_free_odd_count.py 1100
~~~
