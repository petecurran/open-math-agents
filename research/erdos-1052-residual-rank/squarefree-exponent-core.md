# An odd exponent of 2 forces a large odd square

Let \(n\) be unitary perfect with odd \(a=v_2(n)>1\). Write \(w=\omega(a)\) for the number of distinct prime divisors of \(a\), and \(E_p=v_p(n)\). Then
\[
\boxed{\displaystyle
\sum_{\substack{p\ {\rm odd\ prime}\\p=3\ {\rm or}\ p\equiv2\ (3)\ {\rm or}\ p\equiv19\ (24)}}
       \left\lfloor E_p/2\right\rfloor\ \ge\ 2^{w-1}.}
\]
In particular **the largest odd square dividing \(n\) is at least \(3^{2^w}\)**. The bound allows any number of simple primes, every missing predecessor and every unitary perfect number with the stated exponent. For example, five distinct primes dividing \(a\) force an odd square of at least \(3^{32}\). If the only repeated odd component is \(3^{11}\), then at most three distinct primes divide \(a\).

For **every fixed powerful core** \(c=\prod_{p>2,\ E_p\ge2}p^{E_p}\), the eligible \(a\) have relative natural density zero among odd integers. The bound limits \(w\) by a constant depending only on \(c\). For completeness, fix \(M\) exceeding that limit and split a finite set of odd primes into \(M\) disjoint groups. The groups can be chosen so that the product of \(1-1/p\) in each is arbitrarily small because the prime reciprocal sum diverges. An eligible exponent misses an entire group. The Chinese remainder theorem and the union bound now give arbitrarily small upper density. Finiteness at fixed \(c\) still requires control of the sizes and powers of the remaining primes. [Live fixed-core reduction](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [Earlier linear valuation counts](seed-prime-lifting.md)

## Counting the factors congruent to 3 modulo 8

Write \(S=2^a+1\) and \(\Omega_{b(m)}(x)=\sum_{p\equiv b\bmod m}v_p(x)\). Every prime dividing \(S\) is 1 or 3 modulo 8. Indeed \(2^a\equiv-1\bmod p\) with odd \(a\) makes \(-2\) a quadratic residue. For each odd \(d\) write \(F_d=\Phi_{2d}(2)\). The cyclotomic product is \(2^d+1=\prod_{e\mid d}F_e\).

We have \(F_d\equiv3\bmod8\) at every squarefree \(d\), including \(F_1=3\), and \(F_d\equiv1\bmod8\) otherwise. Induct on \(d>1\). The left side is 1 modulo 8. If \(d\) is squarefree, it has an odd number of proper squarefree divisors; otherwise all its \(2^{\omega(d)}\) squarefree divisors are proper. The residues of the other proper factors are 1 by induction. Since 3 is its own inverse modulo 8, the assertion follows. Consequently all \(2^w\) squarefree divisors of \(a\) contribute at least one prime congruent to 3 modulo 8, counted with multiplicity in \(S\):
\[
                2^w\ \le\ \Omega_{3(8)}(S).
\]
This count has no loss when one prime occurs at several indices. [Cyclotomic polynomial product](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf)

## Allocating the counted prime factors

Put \(m=n/2^a\) and \(D_p=\operatorname{oddpart}(p^{E_p}+1)\) for \(p\mid m\). Taking odd parts in the unitary-perfect product identity gives \(m=S\prod_{p\mid m}D_p\). Apart from 3, the primes congruent to 3 modulo 8 are 11 or 19 modulo 24.

* Every copy of a prime \(q\equiv11\bmod24\) in \(S\) uses one factor counted by \(\Omega_{2(3)}(m)\), through \(S\) itself.
* For each \(q\equiv19\bmod24\) dividing \(S\) to any positive valuation with \(E_q\) odd, \(D_q=(q^{E_q}+1)/4\equiv2\bmod3\). It supplies at least one factor to \(\Omega_{2(3)}(m)\). These contributions use distinct \(D_q\) terms and are disjoint from the count through \(S\).
* At every \(q\equiv19\bmod24\) dividing \(S\), we have \(v_q(S)\le E_q=2\lfloor E_q/2\rfloor+\mathbf1_{E_q\ {\rm odd}}\). The previous point covers the possible final unit.

It follows that
\[
 \Omega_{3(8)}(S) \le v_3(S)+\Omega_{2(3)}(m)
                         +2\sum_{q\equiv19(24)}\lfloor E_q/2\rfloor .
\]
Let \(C\) count the primes \(p\equiv2\bmod3\) with \(E_p\) odd. Each corresponding \(D_p\) is divisible by 3, so \(C+v_3(S)\le E_3\). Also \(\Omega_{2(3)}(m)=C+2\sum_{p\equiv2(3)}\lfloor E_p/2\rfloor\). Substitution gives \(2^w\le E_3+2\sum_{p\equiv2(3)\text{ or }19(24)}\lfloor E_p/2\rfloor\). As \(w\ge1\), rounding down to pairs proves the boxed bound. [Three kernel-checked counting and congruence lemmas](SquarefreeSeedBudget.lean)

## Extra pairs from repeated factors in the exponent

For \(r\equiv3\bmod8\) dividing both \(a\) and \(S\), let \(m_r=\operatorname{ord}_r(2)/2\). For each \(1\le j\le v_r(a)\), the index \(d=m_r r^j\) divides \(a\) and \(r\) divides \(F_d\) exactly once. To check the valuation, write \(d=m_r t\). Only exponents divisible by \(m_r\) can contribute \(r\) in the cyclotomic product. For each divisor \(u\mid t\), lifting gives \(v_r(2^{m_r u}+1)=v_r(2^{m_r}+1)+v_r(u)\). At \(t=r^j\) subtract the previous \(r\)-power case. All contributing indices except \(m_r r^j\) already divide \(m_r r^{j-1}\), since \(r\nmid m_r\).

If \(d\) is nonsquarefree, \(F_d\equiv1\bmod8\) and \(F_d/r\equiv3\bmod8\). So \(F_d\) contributes at least two factors to \(\Omega_{3(8)}(S)\). The indices for distinct \((r,j)\) differ, because \(r\) is their largest prime divisor and has exponent \(j\). Each is outside the squarefree count. Thus one may **add**
\[
 L(a)=\sum_{\substack{r\equiv3(8)\\r\mid\gcd(a,S)}}\bigl(v_r(a)-\mathbf1_{m_r\ {\rm squarefree}}\bigr)
\]
to the right side of the boxed inequality. In particular this includes \(\max(0,v_3(a)-1)\) extra pairs. [Exact arithmetic replay](check_squarefree_seed_budget.py)
