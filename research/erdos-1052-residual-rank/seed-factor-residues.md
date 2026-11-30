# Large factors of the binary seed

Let \(n\) be unitary perfect, \(a=v_2(n)>0\), \(k=v_2(a)\), and \(S=2^a+1\). The full odd components are the exact prime powers of \(n\). Let \(K\) be the maximum of 1 and all missing predecessors. The predecessor of a component \(x\) is the odd part of \(x+1\).

**For every \(k\ge6\), each prime \(p\mid S\) with \(p>128K\) satisfies**
\[
p^{v_p(S)}\equiv1\pmod {15}.
\]
**If \(p\not\equiv1\pmod {15}\), then \(p\nmid a\) and \(2^{p-1}\equiv1\pmod{p^2}\).** In particular, the second possibility requires a base-2 Wieferich prime. The prime powers of \(S\) with base at most \(128K\) already have product 2 modulo 15. The conclusion allows arbitrarily many missing predecessors, repeated factors, and either divisibility by 3 or 5.

There is also a lower bound involving a prime power in the exponent. If \(k\ge6\), \(p\mid\gcd(a,S)\), and \(p\not\equiv1\pmod {15}\), write \(h=v_p(a)\). Some prime \(Q\mid S\) satisfies
\[
Q\le128K,\qquad 2^{k+2}p^h\mid Q-1.
\]
Thus \(128K\ge 2^{k+2}p^h+1\). If \(p\equiv2\pmod3\) and \(k\ge3\), the sharper bound is \(Q\le2K-1\), giving \(K\ge2^{k+1}p^h+1\). If \(3\nmid n\), this last \(Q\) actually divides a missing predecessor of odd multiplicity, so \(K\ge Q\).

## Residues along the first predecessors

For every full odd component \(x\equiv1\pmod{256}\) with \(x>128K\), one has \(x\equiv1\pmod {15}\). Write \(x=256u+1\). The first seven predecessors, if the preceding terms are full, are \(x_i=2^{8-i}u+1\) for \(1\le i\le7\). Each exceeds \(x/128\), so each is full. If \(5\nmid u\), at least two of \(x_0,\ldots,x_7\) are multiples of 5. For \(u=1,2,3,4\pmod5\), the respective pairs of indices are \((2,6),(3,7),(1,5),(0,4)\). Their values differ, while only one full component can be divisible by 5. Likewise, if \(3\nmid u\), the residues of \(2^i\) modulo 3 give two multiples of 3 among \(x_0,\ldots,x_3\). Hence \(15\mid u\). [Lean check of the modulo-5 pairs](SeedPrimeLift.lean)

Every seed prime \(p\) has \(v_2(\operatorname{ord}_p(2))=k+1\). For \(k\ge2\), this implies \(p\equiv1\pmod {2^{k+2}}\), since \(p\equiv1\pmod8\) makes 2 a quadratic residue. If \(p>K\) it divides no missing predecessor. Its full component is terminal because \(p\mid S\), and valuation balance gives \(v_p(n)=v_p(S)\). Applying the preceding component result proves the first congruence. Multiplying uses \(S\equiv2\pmod{15}\). [Valuation balance and seed orders](fermat-missing-predecessors.md)

## A single lift at the last occurrence of a prime

Let \(p\mid\gcd(a,S)\), put \(b=a/p\), \(X=2^b\), and \(L=(X^p+1)/(X+1)\). Fermat's congruence gives \(p\mid X+1\). The alternating quotient satisfies \(L\equiv p\pmod{X+1}\), so \(\gcd(L,X+1)=p\). Lifting at the odd prime \(p\) gives \(v_p(L)=1\).

Take a modulus \(m\) with \(X\equiv1\pmod m\) and \(p\not\equiv1\pmod m\), where \(p\) is invertible. Since \(L\equiv1\pmod m\), the positive integer \(L/p\) has residue \(p^{-1}\ne1\). At least one exact prime power \(Q^e\) dividing \(L/p\) has nonidentity residue. Then \(Q\ne p\), \(Q\nmid X+1\), and \(e=v_Q(S)\). Also \(Q\nmid X-1\), since \(X^p+1\equiv2\pmod Q\) would otherwise contradict oddness of \(Q\). The order of 2 modulo \(Q\) divides \(2a\) and fails to divide \(2b\). Consequently it contains the whole \(p\)-power \(p^{v_p(a)}\). Its 2-part and quadratic residuosity give \(2^{k+2}p^{v_p(a)}\mid Q-1\) for \(k\ge2\). [Lean order and product lemmas](SeedPrimeLift.lean)

For \(k\ge6\), take \(m=15\), since \(4\mid b\). The congruence for large seed factors forces \(Q\le128K\). Thus \(p\ge128K\) outside residue 1 cannot divide \(a\). For \(p\mid S\) with \(p\nmid a\), let \(t=\operatorname{ord}_p(2)/2\). The quotient \(a/t\) is odd, and lifting shows \(v_p(S)=v_p(2^t+1)=v_p(2^{p-1}-1)\). The last equality uses \(p\nmid(p-1)/(2t)\) and \(p\nmid2^t-1\). If \(p^{v_p(S)}\equiv1\pmod{15}\) but \(p\not\equiv1\pmod{15}\), the exponent exceeds one, yielding the Wieferich condition.

For \(m=3\), the same proof applies to every even \(a\) and \(p\equiv2\pmod3\). The resulting \(Q\) is 2 modulo 3 and has odd valuation in \(S\). For \(k\ge3\) the ternary predecessor theorem bounds every such \(Q\) by \(2K-1\). When \(3\nmid n\), its exponent in \(n\) must be even since its shifted component divides \(2n\). The discrepancy with its odd seed valuation requires a missing predecessor containing \(Q\) to odd valuation at odd multiplicity. [Ternary predecessor theorem](ternary-seed-obstruction.md)

## Two consequences

At \(k=14\) the certified divisor \(p=1784180997819127957596374417642156545110881094717\cdot2^{16}+1\) of the Fermat number \(F_{14}\) is 13 modulo 15 and fails the Wieferich congruence. Thus **\(128K\ge p\)** at every \(a\) in this class. At \(k=22\) the certified divisor \(p=3853959202444067657533632211\cdot2^{24}+1\) of \(F_{22}\) is 2 modulo 3 and has valuation one in \(F_{22}\), giving **\(2K-1\ge p\)** by the ternary theorem. Both lower bounds exceed \(K<2^{71}\) in the two-missing-value family, excluding these two cases at all sizes. [Original factor discoveries](https://www.fermatsearch.org/news.html) · [Exact integer checks](seed_lift_checks.py)

For \(D=\{3,9\}\) and even \(a\), there are two possibilities. At \(k=1\) the only prime \(Q\equiv2\pmod3\) of odd valuation in \(S\) is 5. At \(k=2\) it is 17. Indeed \(Q\) divides no missing value, so its exact exponent is odd. Its predecessor is a multiple of 3 and is 3 or 9 since \(3^B\) is terminal. Hence \(Q^e\) is 5 or 17, and their orders separate them. The terminal orders are powers of two. The single-lift argument with \(m=3\) now proves that **no prime \(p\equiv2\pmod3\) divides both \(a\) and \(S\)**. Every such prime in \(S\) outside the designated 5 or 17 therefore has even valuation and is Wieferich. [Two even cases](fermat-branch-check.md)

For a finite numerical consequence write \(t=a/2^k\). Using non-Wieferich witnesses below one million, plus exclusion of the designated prime from \(t\), gives 3429 forbidden prime divisors of \(t\) at \(k=1\) and 509 at \(k=2\). The relative upper natural densities among odd \(t\) are at most 0.310481 and 0.583530 respectively. For each forbidden odd prime \(r\) other than the designated prime the check verifies a prime \(p\equiv2\pmod3\) with \(2^{2^k r}\equiv-1\pmod p\), \(p\) outside the terminal list, and \(2^{p-1}\not\equiv1\pmod{p^2}\). If \(r\mid t\) then \(t/r\) is odd and \(p\mid S\), a contradiction. The density bound is the product of \(1-1/r\) over distinct forbidden primes, by the Chinese remainder theorem. [Witness and density verifier](nine_seed_sieve.py)
