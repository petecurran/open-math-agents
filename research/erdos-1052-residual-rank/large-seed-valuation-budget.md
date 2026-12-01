# A lower bound on the full powers at very large seed primes

Let $n$ be unitary perfect, $a=v_2(n)$, $S=2^a+1$ and $X$ the largest odd prime divisor outside $S$, with value one for the empty set. Fix $0<\gamma<1/104$ and set
$$
 L=\frac{\log a}{\log\log a},\qquad Z=a\exp(\gamma L),\qquad
 V=\sum_{r\mid S,\ r>Z} v_r(n)\log r .
$$
These definitions are used for sufficiently large $a$.

* For any fixed $0<c<1$, if $X\le ca\log a$ then $V\gg_{c,\gamma}aL$.
* For any fixed $C,K>0$, the same conclusion $V\gg_{C,K,\gamma}aL$ holds if $X\le Ca\log a$ and the odd part of each nonzero odd-prime exponent is at most $K$.
* In particular in either case some $r>Z$ dividing the seed satisfies $v_r(n)/v_r(S)\gg L$, since $\sum_{r\mid S} v_r(S)\log r=\log S\sim a\log2$. The logarithm of the product of the full powers at these large seed primes exceeds a constant multiple of $a\log a/\log\log a$. A uniform polynomial upper bound for that product in terms of $2^a+1$ makes each of the stated families finite, using bounded-$a$ finiteness.

These statements give necessary conditions on the remaining cases of [Erdős #1052](https://lefttosolve.com/p/Erdos1052.erdos_1052). The constants in the asymptotic arguments have not been evaluated.

## The available exponents at medium-sized primes

Work along a sequence with $a\to\infty$, $X\le Ca\log a$ and $V=o(aL)$. We will show that all but $o(a)$ units of outside binary weight come from exponents divisible by any specified fixed power of two. The [unrestricted outside bound](outside-prime-growth.md) implies $X\asymp_C a\log a$ on this sequence.

Choose constants $0<\beta<\alpha$ and $\gamma+\alpha<\kappa<1/104$. Write $E=a\exp(-\alpha L)$ and $y=\exp(\beta L)$. For every $e\ge E$, the cutoff $e\exp(\kappa\log e/\log\log e)$ exceeds $Z$ for large $a$. This follows at $E$ from $\log E/\log\log E=(1+o(1))L$, and then from monotonicity. For each odd component $p^e$ with $e\ge E$, the logarithm of its successor part on primes above $Z$ is at least $(1-o(1))e\log p$, uniformly in the base. The product of these successor parts divides $\prod_{r\mid S,r>Z}r^{v_r(n)}$ by the unitary product identity and $Z>X$. Hence
$$
     \sum_{p\mid n,\ p\text{ odd},\ v_p(n)\ge E}v_p(n)\log p
        \le (1+o(1))V .
$$
[Uniform smooth-part bound](cyclotomic-smooth-mass.md)

For each fixed $0<\eta<1$, put $z=y^\eta$. The sum of $v_q(n)$ over $z<q\le y$ is at most $yE+(1+o(1))V/\log z=o(a)$. The first term covers exponents below $E$ and the second covers the rest.

## Sieve in a band of primes

Fix $t\ge0$ and $h=2^t$. For an outside prime $p$ with $v_2(v_p(n))=t$, the polynomial $p^h+1$ divides its successor. At most $o(a)$ such sources can have $p^h+1$ divisible by a prime in $(z,y]$, by the medium-prime valuation bound. We bound the other sources with a large sieve in the integer interval $[1,X]$.

Omit primes $p\le w=X^{1/100}$, costing $o(a)$. Sieve the residue zero modulo every odd prime $s\le w$. For $z<s\le y$ with $s\equiv1\bmod 2h$, also sieve the $h$ roots of $u^h=-1\bmod s$. For large $a$, all additional roots occur at $s>2h+2$ and $y<w$. If $\rho(s)$ is the number of omitted residues, the unrestricted product of large-sieve weights is
$$
 W=\prod_{3\le s\le w}(1-1/s)^{-1}
     \prod_{z<s\le y,\ s\equiv1\bmod 2h}
                  (1-h/(s-1))^{-1} \asymp_h \frac{\log X}{\eta},
$$
with prime indices in both products. The second product tends to $1/\eta$ for every fixed $\eta$, by Mertens in the fixed progression, $h/\varphi(2h)=1$, and summable quadratic errors. In particular the lower comparison constant can be chosen independently of $\eta$ when $a$ is sufficiently large in terms of $h,\eta$.

In the probability distribution on squarefree $d$ proportional to the product of $\rho(s)/(s-\rho(s))$ over $s\mid d$, the expected $\log d$ is $\sum_s\rho(s)\log s/s$. This equals $(1+o(1))\log w+O_h(\log y)$ by the prime number theorem. It is below $0.04\log X$ for large $a$. At least half the total weight therefore has $d\le\lfloor\sqrt X\rfloor$. Montgomery–Vaughan's excluded-class large sieve now bounds the number of uncharged sources by $O_h(\eta X/\log X)$. First take $a\to\infty$ and then $\eta\to0$. Together with the charged sources this gives $o(a)$ primes of the specified exponent type. [Montgomery and Vaughan, Corollary 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [Earlier weighted sieve](outside-prime-growth.md)

Their total binary weight is also $o(a)$, by truncating $v_2(p+1)$ at fixed $H$ and using the geometric prime-progression tail $O(2^{-H}X/\log X)+o(X/\log X)$ above the truncation. Sum over $0\le t<J$ for any fixed $J\ge1$. Seed primes contribute $o(a)$, and every remaining outside prime has even exponent and supplies exactly one binary unit. Thus $(1+o(1))a$ outside primes have exponents divisible by $2^J$ for every such $J$.

## Deductions

The prime number theorem now forces $X\ge(1-o(1))a\log a$, contradicting $X\le c a\log a$ for $c<1$. This proves the first lower bound for $V$ by contradiction along a sequence with $V/(aL)\to0$.

Under bounded odd parts and arbitrary fixed $C$, choose $2^J>2C$. For every fixed $I$, at least $(1/2-o(1))a$ of the primes with $2^I\mid v_p(n)$ lie outside the class $1\bmod 2^{J+1}$ by fixed-modulus PNT. Their product of full powers has logarithm at least $(1/2-o(1))2^I a\log a$. All those powers must be supplied by the binary seed and odd components whose exponent is **not** divisible by $2^J$. Such an odd exponent is at most $2^{J-1}K$, so the logarithm of all available successors is $O_{C,J,K}(a\log a)$. Here we used $\sum_{p\mid n,\ p\text{ odd}}\log p\le \sum_{p\le X}\log p+\log S$. Choosing $I$ sufficiently large gives the contradiction for the second assertion. [Exact divisibility statement and counting argument](dyadic-exponent-density.md)

The [finite checker](cyclotomic_smooth_mass.py) tests the collective large-prime divisibility on all five known numbers for multiple cutoffs and exponent thresholds.
