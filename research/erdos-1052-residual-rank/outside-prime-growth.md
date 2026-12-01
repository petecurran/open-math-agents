# Two large odd primes and the cost of small successor divisors

Let $n$ be unitary perfect, $a=v_2(n)$, $S=2^a+1$, and $X$ the largest odd prime divisor of $n$ outside $S$, with $X=1$ if there is none. All logarithms in the asymptotic statements are natural. Along any sequence of solutions with $a\to\infty$,

$$
 X\ \ge\ (1/2-o(1))\,a\log a .
$$

A *different* prime divisor of $n$, this time dividing $S$, exceeds $a(\log a)^B$ for every fixed $B$ once $a$ is sufficiently large. Thus the second largest distinct odd prime divisor is at least $(1/2-o(1))a\log a$. If the exponents of all odd prime divisors are at most a fixed $K$, the two distinct primes are each at least $c_K a(\log a)^2$ for some $c_K>0$. The latter conclusion allows arbitrarily many repeated odd primes.

These are necessary conditions for an infinite family. For example, for each fixed $K$ the collection of solutions with every exponent at an odd prime at most $K$ and $X\le C a\log a$ is finite for every constant $C$. This uses the event's finiteness theorem at bounded $a$. [Live reductions](https://lefttosolve.com/p/Erdos1052.erdos_1052)

## The unrestricted lower bound

Write $e_p=v_p(n)$ and $b_p=v_2(p^{e_p}+1)$. The product identity gives $\sum_{p\mid n,\ p\ {\rm odd}} b_p=a+1$, and $b_p\le v_2(p+1)$. At seed primes $b_p\le2$. Their number is $o(a)$ because their product divides $2^a+1$. Indeed for fixed $k$ at most $2^k$ of them are below $2^k$, and at most $a/k$ are larger. First let $a$ tend to infinity and then let $k$ tend to infinity. Hence the weight from outside $S$ is $a-o(a)$. [Seed weight proof](outside-support-census.md)

For $x\to\infty$ one has
$$
 B(x)=\sum_{3\le p\le x\ {\rm prime}}v_2(p+1)
 =\sum_{k\ge1}\pi(x;2^k,-1)\ \sim\ \frac{2x}{\log x}.
$$
For a fixed number of terms the prime number theorem for arithmetic progressions gives the constants $1/\varphi(2^k)$, whose full sum is two. For $2^k\le\sqrt{x}$ the Brun–Titchmarsh inequality bounds each term by $O(x/(\varphi(2^k)\log x))$. The sum over $k>J$ in that range is $O(2^{-J}x/\log x)$. Above $\sqrt{x}$, count all integers in the progression and sum only to $\log_2(x+1)$, obtaining $O(\sqrt{x}+\log x)$. This proves the asymptotic by taking $J\to\infty$. Since $a-o(a)\le B(X)$, inversion gives the stated lower bound. More explicitly if $X<a\log a$, then $X$ is eventually at least a positive constant times $a$, so $\log X/\log a\to1$ in that range. [Montgomery and Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [Prime number theorem in fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/BrunTitchmarsh.pdf)

Stewart's Theorem 1 applies to the homogeneous cyclotomic value $\Phi_{2a}(2,1)$, which divides $2^a+1$. Its largest prime factor is greater than $2a\exp(\log(2a)/(104\log\log(2a)))$ for all sufficiently large $a$. This exceeds every $a(\log a)^B$ with $B$ fixed. The unitary identity forces $S\mid n$. [Stewart, On divisors of Lucas and Lehmer numbers, Theorem 1](https://arxiv.org/pdf/1008.1274)

## An inequality that records which small primes receive successors

Fix a nonnegative integer $T$, put $Y=X^{1/100}$, and write
$$
 L_Y=\sum_{3\le q\le Y,\ q\ {\rm prime}}v_q(n),\qquad
 D_T=\#\{p\mid n:p\ {\rm odd},\ p\nmid S,\ 2^{T+1}\mid e_p\}.
$$
For $X$ sufficiently large in terms of $T$, the following bound holds with an implied constant depending only on $T$:
$$
 a+1\ \le\ 2\omega(S)+D_T+
 O_T\left(\frac{X}{(\log X)^2}+L_Y\log X\right).                 \tag{1}
$$

For an outside prime $p$ with $t=v_2(e_p)\le T$, set $h=2^t$. Its successor is divisible by $p^h+1$, since $e_p/h$ is odd. If some odd prime $q\le Y$ divides $p^h+1$, choose one such $q$. Across all these $p$, at most $v_q(n)$ choices can land at $q$. This follows by taking the $q$-valuation of $S\prod(p^{e_p}+1)=2n$. The complete finite valuation identity and the bound for any assignment of recipients are checked in Lean. [Successor payment bounds](SuccessorPayments.lean)

The chosen bases therefore contribute at most $L_Y\log_2(X+1)$ total binary weight. The outside bases with $t>T$ have even exponent and contribute exactly $D_T$.

For each $t\le T$, remove the outside primes $p\le Y$ at an additional total cost $O(Y\log X)$. A remaining uncharged $p$ is a prime above $Y$ for which $p^h+1$ has no odd prime factor up to $Y$. To upper bound its binary weight, count such $p$ in each progression $p=2^k j-1$, $k\ge1$, which counts each $p$ exactly $v_2(p+1)$ times. For $2^k>\sqrt X$, the same integer bound as above contributes $O(\sqrt X+\log X)$ in total. For $2^k\le\sqrt X$, the interval of possible $j$ has length $N\asymp X/2^k$. We show it contains $O_T(N/(\log X)^2)$ surviving integers, uniformly in $k$. Summing the geometric series in $2^{-k}$ gives (1).

For every odd prime $q\le Y$, the class $2^k j-1=0\bmod q$ is forbidden. Additionally $q\equiv1\bmod 2h$ forbids the $h$ classes where $(2^k j-1)^h=-1\bmod q$. These classes are distinct because the multiplicative group modulo $q$ is cyclic and $h$ is a power of two. There are no such additional classes at the other odd primes. In particular the number of excluded classes
$$
 \rho(q)=1+h\,{\boldsymbol 1}_{q\equiv1\bmod 2h}
$$
does not depend on $k$. Omit primes $q\le2h+2$ from this upper-bound sieve so that $\rho(q)<q$.

Apply Montgomery and Vaughan's large sieve for excluded residue classes, Corollary 1, with $z=\lfloor\sqrt N\rfloor$. The survivor count is at most $(N+O(z^2))/L$, where $L$ sums $\prod_{q\mid d}\rho(q)/(q-\rho(q))$ over the squarefree products $d\le z$ of the sieving primes. The unrestricted sum over products from $2h+2<q\le Y$ equals
$$
 W=\prod_q(1-\rho(q)/q)^{-1}\asymp_T(\log Y)^2 .
$$
Indeed the coefficient of $\log\log Y$ in $\sum_q\rho(q)/q$ is $1+h/\varphi(2h)=2$, by Mertens' theorem for the fixed progression. The quadratic errors sum to a constant. For completeness, give each product $d$ probability proportional to its summand in $W$. Each $q$ is included with probability $\rho(q)/q$, independently. Consequently $\mathbb E\log d=\sum_q\rho(q)\log q/q=(2+o_T(1))\log Y$ by the prime number theorem in the same fixed progression and partial summation. Since $N\gg\sqrt X$, $\log z\ge(1/4-o(1))\log X$. Our choice of $Y$ makes the expected logarithm less than half $\log z$, so at least half of $W$ comes from $d\le z$. This proves the required sieve estimate. [Montgomery and Vaughan, Corollary 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

If $e_p\le K$ at every odd prime, choose $2^{T+1}>K$. Then $D_T=0$ and $L_Y\le K Y$. The seed contribution is $o(a)$ and $Y\log X=o(X/(\log X)^2)$. This proves $a\ll_K X/(\log X)^2$. The unrestricted lower bound already gives $\log X\ge(1-o(1))\log a$, proving the second large-prime assertion and the finiteness consequence.

More generally, along any sequence with $a\to\infty$, $X=o(a(\log a)^2)$ and $L_Y\log X=o(a)$, inequality (1) forces $D_T=a-o(a)$ for *each fixed* $T$. Thus a family in this range with few small-prime valuations must put exponents divisible by arbitrarily high fixed powers of two on almost $a$ distinct outside primes.

## Uniform control of the odd abundancy tail

There is a further consequence for a broader family. Suppose fixed constants $C>0$ and $A\ge0$ satisfy $v_q(n)\le Cq^A$ at every odd prime, for every member of the family. This permits exponents increasing with their base. Uniformly for $z\ge3$,
$$
 \sum_{\substack{p\mid n,\ p>z\\p\ {\rm odd}}}\log(1+p^{-e_p})
 \ \ll_{A,C}\ \frac1{\log z}.                                      \tag{2}
$$

To see this, apply the uncharged-prime sieve at $t=0$ to all simple odd primes of $n$ up to $x$, including those in the seed. Its proof needs only the successor identity. Choose $Y=x^\eta$ with $\eta=\min(1/100,1/(4(A+1)))$. Each charged simple prime spends one unit at an odd prime $q\le Y$, so at most $C\sum_{q\le Y}q^A=O_C(x^{1/4})$ simple primes are charged. The count of uncharged ones is $O_A(x/(\log x)^2)$ by the sieve proof above, now with fixed $\eta$ and only the progression $k=1$ needed. Hence the number of simple odd primes up to $x$ is uniformly $O_{A,C}(x/(\log x)^2)$. Partial summation gives a uniform $O_{A,C}(1/\log z)$ for the sum of reciprocals beyond $z$. All contributions at exponents $e_p\ge2$ together contribute at most $\sum_{m>z}m^{-2}$. Finally $\log(1+u)\le u$.

It follows that for every fixed $j$, the $j$th smallest distinct odd prime is bounded uniformly on this family outside finitely many solutions. Here is a precise way to see it. If this failed, choose distinct solutions $n_i$ with at most $j-1$ odd prime factors through $i$. Bounded-$a$ finiteness gives a subsequence with $a_i\to\infty$. By taking a diagonal subsequence we can fix the eventual exponent, including zero, at each individual odd prime because it has finitely many allowed values. The limiting support would have at most $j-1$ elements. Equation (2) allows passage to the limit in the logarithm of the unitary balance. The binary gain tends to one, so the product of the finitely many surviving odd gains would equal two. With two or more factors the numerator has at least two factors of two and the denominator is odd. With one factor its gain is strictly below two, and the empty product is one. All cases contradict equality.

In particular a hypothetical infinite family obeying the envelope must have a subsequence with an **infinite** set of persistent odd prime powers, whose convergent abundancy product is exactly two. For each odd prime $q$, its limiting exponent bounds the total $q$-valuation of any finite product of successors of the persistent components. Indeed all powers in that finite test eventually agree with their values in the subsequence. The limiting set is closed under taking odd prime factors of successors. This is an additional constraint on the remaining infinite-family case.

For a fixed repeated odd core, earlier work gives a stronger uniform sum over simple primes with a fractional power weight. The polynomial envelope here allows the repeated core and the number of repeated primes to vary. [Fixed-core forest bound](fixed-core-simple-primes.md)

## Finite arithmetic check

The following unconditional finite lower bounds use elementary binary weight counting alone. For each $2^k$ up to 65,536 find all seed primes up to that cutoff by modular powers. If their product is $U$, the number of additional seed primes is at most $\lfloor(a-\lfloor\log_2 U\rfloor)/k\rfloor$. Give each additional one unit of weight for even $a$ and at most two for odd $a$. Invert the exact prefix sums of $v_2(p+1)$ to bound $X$.

| $a$ | Minimum outside weight | Lower bound on $X$ |
|---:|---:|---:|
| 100 | 94 | 211 |
| 1,000 | 938 | 3,359 |
| 10,000 | 9,376 | 45,179 |
| 100,000 | 93,751 | 570,463 |
| 1,000,000 | 937,501 | 6,875,839 |

The checker also verifies the small-prime charges on all five known examples and compares the root-count formula with direct enumeration. These finite controls accompany the analytic argument. [Arithmetic checker](outside_prime_growth.py)
