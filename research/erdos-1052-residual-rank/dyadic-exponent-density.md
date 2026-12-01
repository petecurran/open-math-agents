# Binary exponents possible when odd prime exponents have bounded odd parts

Fix $C,K>0$. Consider unitary perfect numbers with $a=v_2(n)$, largest outside prime $X\le C a\log a$, and odd parts of all nonzero exponents $v_p(n)$ for odd primes $p$ at most $K$. This permits arbitrarily high powers of two in the exponents, arbitrarily many prime factors, and arbitrarily large seed primes. The following conclusions hold.

1. There are only $O_{C,K}(x/\log x)$ distinct eligible binary exponents $a\le x$. For each fixed positive integer $h$, at most $O_{C,K,h}(\log x)$ of them are $h$ times a prime.
2. There is a finite set of odd primes $Q$ and a constant $\delta>0$ such that at every sufficiently large eligible $a$, some $q\in Q$ has $\delta a\le v_q(n)\ll_{q,C,K}a$. For this base almost all of $q^{v_q(n)}+1$, measured by its logarithm, must go to large seed primes with arbitrarily high relative multiplicities and arbitrarily high orders of Wieferich lifting. Consequently adding a uniform bound on $v_r(n)/v_r(2^a+1)$ at the seed primes $r>X$ makes the family finite, for every fixed $C$.

The asymptotic statements count exponents that occur in at least one solution. Their proofs follow.

## Exact divisibility across a residue class

Write $e_p=v_p(n)$ and fix $J\ge1$. Each odd prime $q$ dividing $p^{e_p}+1$ when $2^J\mid e_p$ has $q\equiv1\bmod 2^{J+1}$, by the multiplicative order of $p$ modulo $q$. Therefore
$$
 \prod_{q\mid n,\ q\text{ odd},\ q\not\equiv1\bmod 2^{J+1}} q^{e_q}
 \ \bigg|\ (2^a+1)\prod_{p\mid n,\ p\text{ odd},\ 2^J\nmid e_p}(p^{e_p}+1).
$$
Indeed every prime on the left receives its full valuation in the unitary balance, and none can receive it from an omitted successor. The same result applies to arbitrary subsets of recipients and of the high-exponent donors. [Lean divisibility statement](ResidueClassPayments.lean)

Suppose first that along a sequence with $a\to\infty$ and $X\le C a\log a$ one has $e_q=o(a)$ at every fixed odd prime $q$. The [fixed-recipient sieve](prime-valuations-near-threshold.md) proves that for each fixed $I\ge1$ there are $(1+o(1))a$ outside prime divisors with exponent divisible by $2^I$. By the prime number theorem in the fixed progression $1\bmod 2^{J+1}$, at most $(C/2^J+o(1))a$ primes up to $X$ are in that progression. Choose $2^J>2C$. For every fixed $I$, the logarithm of the left side of the divisibility is at least $(1/2-o(1))2^I a\log a$, since it contains at least $(1/2-o(1))a$ distinct primes to exponent at least $2^I$, with product of the distinct bases at least the factorial of their count. Thus that logarithm divided by $a\log a$ tends to infinity. This conclusion uses no bound on the odd parts of the exponents.

In particular, on *any* such locally sublinear sequence the normalized logarithm
$$
 \frac1{a\log a}\sum_{p\mid n,\ p\text{ odd},\ 2^J\nmid e_p} e_p\log p
$$
tends to infinity. The extra terms from replacing $\log(p^{e_p}+1)$ with $e_p\log p$ total $O(a)$, since each odd component spends at least one unit out of the binary valuation $a+1$. The binary seed also costs only $O(a)$.

Under the bounded-odd-part hypothesis every exponent in this last sum is at most $2^{J-1}K$. Yet the sum of logarithms of all distinct odd prime bases is at most $\sum_{p\le X}\log p+\log(2^a+1)=O_C(a\log a)$ by Chebyshev's bound. This contradiction excludes the locally sublinear sequence. If no fixed finite $Q$ and $\delta$ worked, then for each $i$ we could choose a solution with $a>i$ and $e_q<a/i$ for all odd primes $q\le i$. These choices would form exactly such a sequence. This proves the lower bound at some $q\in Q$. The large-seed conclusion now follows from the [successor smooth-part and gcd estimates](cyclotomic-smooth-mass.md) with $e=e_q$. Bounded-$a$ finiteness gives the stated consequence for bounded relative seed valuations.

## Upper bound at each fixed odd prime

For any fixed odd prime $q$, a successor $p^{e_p}+1$ divisible by $q$ must have $v_2(e_p)<v_2(q-1)$. With the odd part of $e_p$ bounded, only finitely many positive degrees $e_p\le K(q-1)$ are possible for a contributing odd component. The binary successor contributes $O(a)$ to $v_q(n)$. The contributing odd seed bases cost $O_{q,K}(a)$ in total valuations since their distinct base-logarithms sum to at most $\log(2^a+1)$ and their degrees are bounded.

For each possible degree $m$, all outside primes $p\le X$ contribute at most $O_{q,m}(X/\log X)$ to $\sum v_q(p^m+1)$ for $X\to\infty$. For each $q^j\le\sqrt X$ there are at most $m$ roots of $u^m=-1$ among the units modulo $q^j$, since this group is cyclic. Brun–Titchmarsh bounds the sum of the prime counts over these progressions by $O_m(X/\log X)\sum_j1/\varphi(q^j)$. For $q^j>\sqrt X$ count all integers in the progressions and stop at $q^j\le X^m+1$, giving $O_{q,m}(\sqrt X+\log X)$. Since $X\le C a\log a$, the total is $O_{q,C,K}(a)$. This proves the upper bound for $e_q$. [Brun–Titchmarsh bound](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## Counting the binary exponents

For $a\in[A,2A]$, choose $q\in Q$ as above. The exponent $e_q$ lies between $\delta A$ and $O_{C,K,Q}(A)$ and is a power of two times one of finitely many odd integers at most $K$. This leaves $O_{C,K}(1)$ pairs $(q,e_q)$ in the whole interval.

For each such pair choose the largest prime factor $r$ of $q^{e_q}+1$. The [smooth-part estimate](cyclotomic-smooth-mass.md) gives $r>2CA\log(2A)$ for sufficiently large $A$. In a solution it therefore divides $2^a+1$. Put $d=\operatorname{ord}_r(2)$. It satisfies $d\ge\log_2(r+1)\gg\log A$. An admissible $a$ must be in the single class $d/2\bmod d$ if $d$ is even, with no choices when $d$ is odd. Thus there are $O_{C,K}(A/\log A)$ possibilities on this interval. Summation over dyadic intervals yields the claimed upper count.

If $a=h\ell$ for a prime $\ell$ and fixed $h$, then $d\mid 2h\ell$. For large $A$ we have $d>2h$. It follows that $d/\gcd(d,2h)=\ell$, so each pair $(q,e_q)$ identifies at most one $\ell$. Summing the constant bound over dyadic intervals gives $O_{C,K,h}(\log x)$ possibilities through $x$. Neither counting argument asserts finiteness of the unrestricted set.
