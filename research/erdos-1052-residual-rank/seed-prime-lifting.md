# Counting prime factors of the binary exponent

Let \(n\) be even and unitary perfect, \(a=v_2(n)>0\), and \(B=2^a+1\). Write \(R(y)=\{r\mid y:r\text{ prime},\ r\equiv2\bmod3\}\). Let \(L_2\) be the odd primes congruent to two modulo three that occur at least twice in \(n\). The inequalities below apply with an arbitrary odd powerful core.

## Even binary exponent

Choose any \(T\subseteq R(B)\) and integers \(j_q\ge0\) such that \(\prod_{q\in T}q^{j_q}\mid a\). Put \(b=a/\prod_{q\in T}q^{j_q}\). For even \(a\),
\[
 |R(2^b+1)|+\sum_{q\in T}j_q
 \ \le\ |R(B)|\ \le\ v_3(n)+|L_2|.
\]
Every prime \(p\in R(B)\) dividing \(a\) has a strictly larger prime in \(R(B)\). In particular the largest member of \(R(B)\) is coprime to \(a\). The set is nonempty since \(B\equiv2\bmod3\). [Lean proof](SeedPrimeLifting.lean)

For the lower bound, remove the largest selected prime \(p\) and all its selected copies from the exponent. The existing largest-prime lemma shows that every selected \(q\le p\) still divides the reduced binary increment. Restoring each copy of \(p\) adds a fresh prime congruent to two modulo three. In detail, when \(p\mid x+1,\ x\) is even and \(x\equiv1\bmod3\), the quotient \((x^p+1)/(x+1)\) is 1 modulo 3 and contains exactly one copy of \(p\). Dividing out \(p\) forces a further prime congruent to two modulo three. It cannot divide \(x+1\), by the valuation formula for odd powers. Iterating and inducting on the largest member of \(T\) proves the additive count, retaining the full count at the base. The same largest-prime lemma shows that the new prime exceeds \(p\). The proof builds on @bennybuoy’s single-prime result. [Earlier event reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.lean)

Each \(r\in R(B)\) divides \(n\), by the unitary divisor-product formula. A simple \(r\) supplies at least one factor of three through \(r+1\). All such shifts are distinct factors in the product \(2n\), so at most \(v_3(n)\) primes in \(R(B)\) are simple. The remaining primes belong to \(L_2\), proving the upper bound.

For the [three prescribed cores with sparse additional repeated primes](three-core-stability.md), the earlier interval proof places **every** member of \(R(B)\) among the additional repeated primes. The lower bound therefore holds with the number of such additional primes in residue class two on the right. With a single extra repeated prime \(q\), it follows that \(q\nmid a\).

## Odd binary exponent

Let \(\Omega_2(y)\) count the prime factors of \(y\) congruent to two modulo three, with multiplicity. Then
\[
 1+v_3(a)+\Omega_2(a)\ \le\
 v_3(n)+\sum_{\substack{r\in R(B)\\v_r(n)\ge2}}v_r(n).
\]
To prove this, adjoin the prime factors of \(a\) one at a time, beginning with exponent one. At an odd partial exponent \(d\), write \(x=2^d\). For every odd prime \(p\), the quotient \((x^p+1)/(x+1)\) is \(p\) modulo three because \(x\equiv-1\bmod3\). Every inserted prime congruent to two modulo three therefore adds at least one to \(\Omega_2(B)\). This proves \(\Omega_2(a)\le\Omega_2(B)\) even when some seed factors recur. The argument generalizes the event’s count for the single core \(3^{11}\). [Lean proof of the multiplicity inequality](SeedPrimeLifting.lean) [Earlier fixed-core argument](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.lean)

The binary increment already supplies \(v_3(B)=1+v_3(a)\) copies of three, by lifting the exponent. Every simple member of \(R(B)\) supplies another copy. The contribution of each repeated member to \(\Omega_2(B)\) is at most \(v_r(n)\), because \(B\mid n\). Adding these contributions proves the stated inequality.

Consequently if \(w=v_3(a)+\Omega_2(a)\ge1\), the product \(c\) of the repeated odd prime-power components satisfies \(c\ge3^{w+1}\). If \(v_3(n)\ge2\), the counted powers of 3 and of the repeated members of \(R(B)\) all occur in \(c\). If \(v_3(n)=1\), the displayed inequality forces at least \(w\) copies at repeated members of \(R(B)\). The prime 5 cannot divide \(2^a+1\) for odd \(a\), so these members are at least 11. This gives \(c\ge11^w\ge3^{w+1}\). For example an exponent \(a=5^j\) with \(j\ge1\) needs \(c\ge3^{j+1}\).

## Large factors at the \(3^{11}\) core

Suppose \(c=177147=3^{11}\) and \(a\) is odd. Let \(H(a)\) count the prime factors \(p>2^{54}\) of \(a\) congruent to two modulo three, with multiplicity. Then
\[
                 v_3(a)+H(a)\le 2 .
\]
The original event count allows up to seven factors when all sizes are included. This estimate limits how many of those factors can be arbitrarily large. [Exact interval replay](ternary_eleven.py)

For \(a\ge55\), suppose the left side is at least three. The binary increment spends \(1+v_3(a)\) copies of 3. Adjoin as many of the counted large primes as needed, up to three, to reach four spent copies including the first binary copy. At the step \(d\mapsto dp\), the quotient studied above has a prime \(r\equiv2\bmod3\). If \(r\mid2^d+1\), then \(r^2\mid2^{dp}+1\mid B\), impossible because the only repeated odd prime of \(n\) is 3. Thus each \(r\) is new. The order of \(2^d\bmod r\) divides \(2p\), divides neither \(p\) nor 2, and equals \(2p\). Hence \(r\ge2p+1>2^{55}\). Its shift spends a further copy of 3.

These selected \(r\) are simple vertices supplied by the binary increment. Delete them from the simple-prime forest. Their children may be treated as roots, and no retained simple vertex consumes a deleted vertex. All prescribed forced vertices are smaller than the deleted primes. The remaining forest therefore has four copies of 3 reserved. The original abundance of the removed vertices and the binary component together is at most \((1+2^{-55})^4<1+2^{-52}\). The fixed-core certificate with four copies reserved and this final margin has zero possible completions. It closes at cutoff \(137438953472000\). The program checks all \(1\le a<55\) separately. This section uses a computer-assisted interval proof. The unrestricted \(3^{11}\) case remains open.
