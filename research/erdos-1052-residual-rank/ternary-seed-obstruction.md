# A binary exponent divisible by eight forces a missing value with a prime factor other than 3

Let \(n\) be unitary perfect, \(a=v_2(n)>0\), \(k=v_2(a)\), and \(S=2^a+1\). The odd part of one more than a full odd prime power of \(n\) is its predecessor. Write \(D\) for the predecessors greater than one that are absent from the full components.

**If \(8\mid a\), some \(d\in D\) has a prime factor other than 3 and satisfies \(d\ge2^{k+1}+1\).** This holds with any number of missing values. Consequently, if every missing value is a power of 3, then \(8\nmid a\).

More precisely, consider any prime \(P\equiv2\pmod3\) occurring to odd valuation in \(S\). Either \(P\) divides a missing value, or the predecessor of its full component is the mixed missing value \((P^E+1)/2\), divisible by 3 and at least one more prime. In the second alternative \(E=v_P(S)\) is odd. Distinct primes in this alternative supply distinct mixed values.

## The order obstruction

For any prime \(P>3\), positive \(E,t\), and \(8\mid a\), the two conditions
\[
P\mid 2^a+1,\qquad P^E+1=2\cdot3^t
\]
are incompatible. Indeed \(P-1\mid P^E-1=2(3^t-1)\mid 3^{2t}-1\). Lifting at 2 gives \(v_2(3^{2t}-1)=3+v_2(t)\). Write \(P-1=2^w u\), with \(u\) odd. Then \(2^w\mid8t\) and \(P-1\mid8tu\). From \(2\cdot3^t\equiv1\pmod P\) and Fermat's theorem it follows that \(2^{8u}\equiv1\pmod P\). But \((2^a)^u\equiv-1\pmod P\), while \((2^{8u})^{a/8}\equiv1\pmod P\). This proves the obstruction for every positive \(E\). [Lean proof](TernarySeedOrder.lean)

When \(k\ge3\), the prime \(P\) above satisfies \(v_2(\operatorname{ord}_P 2)=k+1\). Thus \(P\equiv1\pmod8\), and the quadratic character of 2 gives \(P\equiv1\pmod{2^{k+2}}\). If \(P\) divides no missing value, the terminal product identity gives \(E=v_P(n)=v_P(S)\). The predecessor \((P^E+1)/2\) is odd and divisible by 3. The order obstruction rules out every power of 3, so the predecessor has mixed prime factors and is missing. It is at least \((P+1)/2\). Such a prime \(P\) exists since \(S\equiv2\pmod3\). In particular **every** prime \(q\equiv2\pmod3\) of odd valuation in the Fermat number \(2^{2^k}+1\) satisfies \(q\le 2\max D-1\) for \(k\ge3\), since the increasing descent from \(q\) terminates at such a \(P\ge q\). [Terminal identity and Fermat descent](fermat-missing-predecessors.md)

## The case with just one additional power of 3

Suppose \(D=\{3,3^h\}\), \(h\ge2\). Outside the four base examples the bounded-exponent theorem gives \(B=v_3(n)>2^{60}\), \(a>3\cdot10^{32}\), and \(3^h<2^{75}\). The only possible values of \(h\) are
\[
2,3,5,7,9,13.
\]
If \(a\) is even, **only \(h=2\) remains**. In that case either \(a\equiv2\pmod4\) and 5 is full and terminal with \(5\nmid a\), or \(a\equiv4\pmod8\) and 17 is full and terminal with \(17\nmid a\). Existence in these cases is open. [Bounded-exponent theorem](five-exclusion.md)

For the computation, \(2\le h\le47\). Use the established cutoff forest on roots \(1,3,3^h\), allowing every birth multiplicity and the total cost of all candidate vertices. The seed contributes less than \(2^{-200}\) in log abundance. The full \(3^B\) is terminal and exceeds every cutoff. The existing directed log intervals and geometric continuation bound cover the unknown tails. At heights from 76 to 126 the exact graph excludes 40 of the 46 roots. [Forest and tail bounds](small-two-register-exponents.md) · [Replay](large_three_registers.py)

For even \(a\), any terminal seed prime \(P\equiv2\pmod3\) of odd valuation has \(E=v_P(S)\) odd. Its predecessor is divisible by 3, so it must be 3 or \(3^h\). Here \(3^B\) has no child because a missing 3 has already used some 3-adic valuation. Each seed prime is 1 modulo 4, since its order of 2 is divisible by 4. Thus \(P^E+1=2\cdot3^t\) with \(t=1\) or \(h\). If \(E>1\), the first-predecessor factorization at a non-Mersenne prime gives two distinct odd prime factors, impossible. Hence \(E=1\), and \(P=5\) or \(P=2\cdot3^h-1\). The only primes of the latter form on the six-value list are 17, 53 and 4373. [First-predecessor factorization](uniform-component-exponents.md)

If \(k=2\), the possible terminal prime must be 1 modulo 8. This leaves 17 and \(h=2\). If 17 occurred to even valuation in \(S\), the descent beginning at \(2^4+1\) would force a larger terminal prime of the same kind. Therefore it occurs exactly once, and lifting gives \(17\nmid a\). The general order obstruction covers \(k\ge3\).

If \(k=1\) and \(5\mid a\), then \(10\mid a\) and \(2^{10}+1=5^2\cdot41\). Since 41 is outside the possible terminal list, its valuation in \(S\) is even. Lifting at 41 forces \(410\mid a\). Now 10169 is prime, is 2 modulo 3, and occurs exactly once in \(2^{410}+1\). Start the same increasing descent at \(b=410\), whose quotient into \(a\) is odd. It gives a terminal prime at least 10169, whereas the list ends at 4373. Hence \(5\nmid a\), and lifting gives \(v_5(S)=1\). Freeze the terminal path \(3\to5\). Each of the five odd \(h\) then closes at graph height 17.

## A bound on the other missing paths when 5 is terminal

For **any** unitary perfect \(n\) with \(v_3(n)\ge7\), \(a\ge13\), and full terminal 5, the weight of actual births from missing values other than 3 satisfies
\[
T=\sum_{\operatorname{pred}(q)\in D\setminus\{3\}}\frac1{q+1}>\frac1{64}.
\]
This permits arbitrary missing sets. Remove their paths except those starting at 3, retaining the paths starting at 1. The full \(3^B\) is terminal because 5 has predecessor 3. Charge its log factor separately at most \(3^{-B}\). Freeze the remaining terminal path \(3\to5\). At cutoff \(2^{26}\), bound every other tree by its vertex followed by the largest available child contribution. Sum this upper bound across all births from 1 or 3 and add the geometric tail. Exact rational intervals leave a gap greater than \(32428/10^6\) below \(\log 2\) before the seed and \(3^B\) are paid.

If \(T\le1/64\), the removed product has log at most \(\log(32/31)\), by the actual-birth loss estimate. Even after adding \(2^{-13}+3^{-7}\), the result is below the gap, as witnessed by the three-term alternating upper bound for \(\log(1+1/31)\). [Actual-birth inequality](actual-birth-weight.md) · [Exact gap calculation](large_three_registers.py)

~~~sh
g++ -O3 -std=c++17 missing_three_graph.cpp -o /tmp/ternary-seed-graph
python3 large_three_registers.py /tmp/ternary-seed-graph --replay
~~~
