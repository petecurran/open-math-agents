# A bound on the 3-adic part of the binary exponent and a count of simple prime factors

Write \(a=v_2(n)>0\), \(B=v_3(n)\), and let \(D\) be the missing predecessors of a unitary perfect number. A full odd component is \(p^{v_p(n)}\), and a simple prime has exponent one in \(n\). Let \(C\) count full components congruent to 2 modulo 3. Let \(R\) count simple primes \(r\equiv7\pmod{12}\) for which \(v_2(r+1)\) is even. Define
\[
M=\#\{d\in D:d\equiv2\pmod3\}
  +\#\{p\text{ prime}:p\equiv19\pmod{24},\ p\mid\textstyle\prod_{d\in D}d\}.
\]
The empty product is one. For **every odd \(a\)**, setting \(s=v_3(a)\), one has
\[
2s\le B+M,\qquad s\le C+M+1,\qquad s\le R+M+1.
\]
When the binary seed supplies all the 3-adic valuation, \(B\le M+2\). If \(B\ge3\) in that case, an actual missing value has size at least \((3^{B-1}+1)/2\). No bound on the number or size of other prime factors is assumed.

In the family with at most one missing predecessor besides 3, every number beyond 6, 60, 90 and 87360 has **more than 25 quadrillion distinct simple primes** counted by \(R\), at every binary exponent. When the missing values are exactly 3 and 9 and \(a\) is even, at least \(2^{59}\) such primes and at least \(2^{59}+1\) further simple primes congruent to 2 modulo 3 are required. These are necessary conditions for an additional member.

## One distinct seed prime for each ternary layer

For odd \(a=3^s u\), \(3\nmid u\), each \(2\le i\le s\) supplies a different prime \(P_i\equiv19\pmod {24}\) of odd valuation in \(2^a+1\) with
\[
 v_3(\operatorname{ord}_{P_i}(2))=i,\qquad P_i\ge 2\cdot3^i+1 .
\]
When \(u>1\) the same holds for \(i=1\). To see this, put \(X=2^{3^{i-1}u}\) and take the quotient
\[
L=(X^3+1)/(X+1)=X^2-X+1.
\]
Here \(X\equiv-1\pmod3\), so \(v_3(L)=1\), and \(8\mid X\) in the stated range, so \(L/3\equiv3\pmod8\). Every odd prime divisor of \(2^a+1\) is 1 or 3 modulo 8: the order of 2 has 2-part exactly two, whereas primes 5 modulo 8 have order divisible by four and primes 7 modulo 8 have odd order, by the quadratic character of 2. Thus a prime \(P_i\equiv3\pmod8\) occurs to odd exponent in \(L/3\).

Since \(\gcd(L,X+1)=3\), the prime \(P_i\ne3\) divides neither \(X+1\) nor \(X-1\). Its order divides \(2\cdot3^iu\) and fails to divide \(2\cdot3^{i-1}u\), giving the exact 3-adic order index and \(P_i\equiv1\pmod3\). Subsequent cubings preserve the valuation at \(P_i\), since the alternating quotient is 3 modulo any prime dividing the previous seed. Consequently its valuation in the final seed is odd. The exact index proves distinctness. The modulo-8 seed idea also occurs in the team's work on a single prime binary exponent. Here every ternary layer is used with arbitrary odd cofactor and unrestricted seed valuations. [Earlier team residue result](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H4.R1.lean)

At most \(M\) layers can be lost as follows. If \(P_i\) divides a missing value it is counted by the second term of \(M\). Otherwise its exact exponent \(E\) equals its odd seed valuation by terminal valuation balance. Its predecessor is \(x=(P_i^E+1)/4\equiv2\pmod3\), since \(P_i^E\equiv19\pmod{24}\). If \(x\) is missing it is counted by the first term of \(M\). These \(x\) are distinct, because \(4x-1\) identifies a unique prime base. In every other layer \(x\) is full. Then \(E=1\), since an odd proper power at a non-Mersenne prime has a mixed predecessor. The prime \(P_i>3\) is 3 modulo 8 and hence non-Mersenne. Thus the layer gives both a simple \(P_i\) counted by \(R\) and a full \(x\) counted by \(C\). Each such \(x\) supplies at least one further 3 in addition to the \(s+1\) supplied by the seed. This proves the three inequalities. In the binary-only case the last layer is lost; either a missing value is divisible by \(P_s\), or the missing value equals \((P_s^E+1)/4\). Both give the stated size bound. [Odd-power predecessor factorization](uniform-component-exponents.md) · [Terminal valuation identity](fermat-missing-predecessors.md)

There is also a product bound for the missing values. Set \(w=\#\{d\in D:d\equiv2\pmod3\}\) and \(h=\max(0,s-1-C-w)\). Among layers \(2,\ldots,s\), at most \(C\) have a full predecessor at a base absent from all missing values, and at most \(w\) others have the predecessor itself missing. All remaining distinct layer primes divide the product of the missing values. In increasing order of their layer indices their sizes are therefore bounded below by \(2\cdot3^2+1,\ldots,2\cdot3^{h+1}+1\). For \(h>0\),
\[
\prod_{d\in D}d\ \ge\ \prod_{i=2}^{h+1}(2\cdot3^i+1)\ >\ 2^h3^{h(h+3)/2}.
\]
When all the 3-adic valuation comes from the binary seed and \(B\ge3\), one may take \(h=\max(0,B-2-w)\), since then \(C=0\) and \(s=B-1\).

## Counting simple children

Outside at most one exception, each nonterminal full \(q\equiv2\pmod3\) has a different child counted by \(R\). Indeed its unique ordinary child has the form \(z=2^j q-1\). If \(3\mid z\) then \(z=3^B\), possible only once, and never when \(B\) is odd because then its predecessor is 1 modulo 3. Otherwise \(j\) is even, \(z\equiv1\pmod3\), and \(z\equiv3\pmod4\). Its prime-power exponent is odd. A proper odd power with full predecessor must have Mersenne prime base. Every Mersenne prime greater than 3 has the form \(2^t-1\) for odd \(t\), and its odd powers have \(v_2(z+1)=t\). This contradicts even \(j\). Hence \(z\) is a simple prime of the claimed class. Predecessors are unique, giving injectivity.

For a terminal \(q=p^E\equiv2\pmod3\), the base \(p\equiv2\pmod3\) either divides a missing predecessor or belongs to the binary seed. In the latter case \(p\not\equiv7\pmod8\), so \(v_2(q+1)=v_2(p+1)\le2\). At even \(a\), \(p\equiv1\pmod4\), so this valuation is one. For a given missing predecessor divisible by 3 there are at most two such terminal components, or one at even \(a\). If the predecessor is full, it is \(3^B\) and has at most one ordinary child. This proves, for all \(n\),
\[
C\le R+\#\{p\equiv2\pmod3:p\text{ prime},\ p\mid\textstyle\prod D\}
       +(1+\mathbf1_{a\text{ odd}})\#\{d\in D:3\mid d\}+2.
\]
The final two allowances disappear when 3 is missing and \(B\) is odd.

## The large-exponent family

The earlier classification gives \(D=\{3,d\}\), \(d<2^{71}\), and odd prime \(B>2^{60}\) for every additional member. Set \(H=\max(1,v_3(d))\le44\). Since 3 is missing, \(3^B\) has no child and every nonbinary 3-supplier has predecessor 3 or \(d\). Hence \(B\le v_3(2^a+1)+HC\). There are at most 30 distinct prime factors of \(d\) in residue 2 modulo 3 since \(5^{31}>2^{71}\), so \(C\le R+34\). Also \(M\le31\) by the same product bound. At odd \(a\) the layer theorem yields \(v_3(2^a+1)=s+1\le R+33\); at even \(a\) the seed valuation is zero. Consequently
\[
B\le45R+1529.
\]
This gives the advertised 25 quadrillion bound. For \(D=\{3,9\}\) and even \(a\), \(B\le2C\). Every class-2 component has predecessor 3 or 9 and therefore is simple by the odd-power factorization. Its base is non-Mersenne. Exactly one is terminal, since the only possible terminal seed of that class is 5 or 17 according to \(v_2(a)\), and at least one occurs to odd valuation. The simple children therefore give \(R\ge C-1\). [Earlier exponent bound](five-exclusion.md) · [Missing-value cutoff](parity-birth-weight.md) · [Terminal seed classification](seed-factor-residues.md)
