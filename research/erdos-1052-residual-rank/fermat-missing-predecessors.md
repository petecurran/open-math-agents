# A Fermat divisor forces a large missing predecessor

Let \(n\) be unitary perfect, \(a=v_2(n)>0\), \(B=v_3(n)\), and \(K=\max(D(n)\cup\{1\})\), where \(D(n)\) is the set of odd predecessors greater than 1 that are absent from the full components. A full component is an exact odd prime power in \(n\). Assume \(k=v_2(a)\ge2\). If \(q\equiv2\bmod3\) is any prime of odd valuation in \(F_k=2^{2^k}+1\), then

\[
 q\le 2K-1\qquad\text{or}\qquad
 B>0,\quad 2^{k-1}\mid B,\quad q\le2\cdot3^B-1<8K .
\]

In the second alternative the full component \(3^B\) has the child \(2\cdot3^B-1\), which is itself a full prime power whose base divides \(2^a+1\). At least one such \(q\) exists because \(F_k\equiv2\bmod3\). This result allows arbitrary missing sets and multiplicities.

In particular **if \(8\mid a\), some missing predecessor is at least \(2^{v_2(a)+1}+1\)**. If \(3^B\) is terminal, \(B=0\), or \(B\) is odd, the sharper \(q\le2K-1\) always holds.

## Odd valuations in the binary seed

Write \(S=2^a+1\). Each prime \(P\mid S\) has multiplicative order of 2 with 2-adic valuation \(k+1\), since its order divides \(2a\) and does not divide \(a\). Thus \(P\equiv1\bmod8\); quadratic residuosity of 2 gives \(P\equiv1\bmod 2^{k+2}\). The full \(P\)-power is terminal. Indeed an outgoing edge would use the entire \(P\)-valuation on its own, although the seed already supplies \(P\). After cancelling ordinary edges the product of the terminal components equals the seed times the product of all missing predecessors counted with multiplicity. [Terminal identity and predecessor descent](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md)

Suppose \(P\equiv2\bmod3\) occurs with odd valuation in \(S\). If \(P\) divides some missing value, then \(P\le K\). Otherwise the terminal identity gives \(E=v_P(n)=v_P(S)\) odd. The predecessor \(e=(P^E+1)/2\) is odd and divisible by 3. If it is missing, then \(P\le2K-1\). If it is full, it equals \(3^B\) with \(B>0\). In this case \(3^B\equiv1\bmod 2^{k+1}\) because \(P\equiv1\bmod 2^{k+2}\). Thus \(B\) is even and \(v_2(3^B-1)=2+v_2(B)\) implies \(2^{k-1}\mid B\). Every even full exponent at 3 satisfies \(3^B<4K\) by the earlier component obstruction. [Even-exponent proof](uniform-component-exponents.md)

## From a divisor of \(F_k\) to one of odd valuation in \(S\)

Start with \(b=2^k\) and the stated \(q\); maintain that \(a/b\) is odd and \(q\equiv2\bmod3\) has odd valuation in \(2^b+1\). If its valuation in \(S\) is odd we are done. Otherwise lifting gives \(q\mid a/b\). Set \(b'=bq\) and \(L=(2^{b'}+1)/(2^b+1)\). Substituting \(2^b=-1\) into the alternating quotient shows that the only possible common prime of \(L\) and \(2^b+1\) is \(q\); lifting gives \(v_q(L)=1\). Since \(b\) is even, \(L\equiv1\bmod3\), so \(L/q\equiv2\bmod3\). Some new \(Q\equiv2\bmod3\) occurs to odd valuation in \(L/q\), hence also in \(2^{b'}+1\). Its order divides \(2bq\) and does not divide \(2b\), since \(Q\) divides neither \(2^b+1\) nor \(2^b-1\). Thus \(q\mid Q-1\) and \(Q>q\). Replace \((b,q)\) by \((b',Q)\). This increasing sequence of prime divisors of the fixed \(S\) terminates. This descent extends the team's argument to arbitrary missing sets by keeping the possible child of \(3^B\).

Every starting \(q\) is therefore bounded by a terminal seed prime \(P\) of odd valuation as above. Finally, if \(k\ge3\), the first alternative yields \(K\ge(q+1)/2\ge2^{k+1}+1\). In the second, \(4K>3^B\ge3^{2^{k-1}}\), and \(3^{2^{k-1}}>4(2^{k+1}+1)\) for \(k\ge3\), first at \(k=3\) and then by squaring. This proves the unconditional bound.
