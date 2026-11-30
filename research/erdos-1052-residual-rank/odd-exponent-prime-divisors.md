# Prime divisors of the exponent of 2 at every odd exponent

Let \(n\) be unitary perfect, with **odd** \(a=v_2(n)\). Each odd prime divisor \(p\) of \(n\) has full component \(p^{v_p(n)}\). The predecessor of a full component \(x\) is the odd part of \(x+1\). Let \(D\) be the set of predecessors greater than 1 absent from the full components, and let \(K=\max(D\cup\{1\})\). For every prime \(r\equiv2\bmod3\) dividing \(a\),
\[
                         r^{v_r(a)}\le 2K-1 .
\]
There is no restriction on the number of components or the multiplicities of the missing values.

For each fixed \(K_0\), the eligible exponents with \(K\le K_0\) have **relative natural density zero among the odd integers**. They avoid every odd prime \(r\equiv2\bmod3\) above \(2K_0-1\). For any finite set of these primes the fraction of odd integers avoiding them is \(\prod_r(1-1/r)\) by the Chinese remainder theorem. These products tend to zero by the divergence of the reciprocal prime sum in the progression \(2\bmod3\). The previous Gaussian result gives zero density also within the exponents congruent to 2 modulo 4. The full conjecture still permits unbounded \(K\). [Prime progression divergence](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html) · [Gaussian exponent result](gaussian-seed-layers.md)

## A prime of exact order at each power

Put \(S=2^a+1\). Given \(r^j\mid a\), \(j\ge1\), write \(X=2^{r^{j-1}}\) and \(L=(X^r+1)/(X+1)\). The alternating quotient is \(r\) modulo \(X+1\), and \(r\nmid X+1\). Indeed, Fermat's congruence gives \(2^{r^{j-1}}\equiv2\bmod r\) and \(r\ne3\). Thus \(L\) is coprime to \(X+1\). As \(X\equiv-1\bmod3\), \(L\equiv r\equiv2\bmod3\). Choose a prime \(q\equiv2\bmod3\) with odd valuation in \(L\).

This prime has \(\operatorname{ord}_q(2)=2r^j\). Its order divides \(2r^j\), fails to divide the odd \(r^j\) since \(2^{r^j}\equiv-1\bmod q\), and fails to divide \(2r^{j-1}\) since \(q\) divides neither \(X+1\) nor \(X-1\). Hence \(q\ge2r^j+1\). Its valuation in \(2^{r^j}+1\) is odd. Lifting from \(r^j\) to the odd multiple \(a\) increases this valuation by \(v_q(a/r^j)\). A change to even parity forces \(q\mid a\).

If that change occurs, repeat the construction with \(r=q\), for example at \(j=1\). The next prime is strictly larger. All these primes divide the same \(S\), so the process stops at a prime \(Q\equiv2\bmod3\) of **odd final valuation**. It satisfies \(Q\ge2r^j+1\) for the initial layer. The first prime has the exact order above, while later primes can have different orders. [Four Lean lemmas on the pure order, quotient and finite ascent](OddSeedPrimeLayers.lean)

## Bounding the last prime and recovering its ancestors

Since \(a\) is odd, \(3\mid S\). Valuation balance makes \(3^{v_3(n)}\) terminal. It cannot be the predecessor of an odd full component because the seed \(S\) already uses part of its valuation. If \(Q\) divides any missing value, \(Q\le K\). Otherwise its full exponent \(E=v_Q(n)=v_Q(S)\) is odd. An odd seed exponent \(a\) requires \(Q\equiv1,3\bmod8\), by the quadratic character of 2. Therefore the predecessor \(d=(Q^E+1)/2^u\) has \(u=1\) or 2. It is divisible by 3 and is missing by terminality. This gives \(Q\le4K-1\), proving the bound. Every \(p\equiv2\bmod3\) above \(4K-1\) dividing \(S\) has even valuation, cannot divide \(a\), and is base-2 Wieferich by lifting from its order. [Terminal identity](fermat-missing-predecessors.md) · [Lifting at a fixed prime](seed-factor-residues.md)

For a given \(D\), form a finite set of candidate endpoints. Include prime divisors of \(\prod D\) congruent to 2 modulo 3 and any seed prime \(Q\) of this residue class for which \(Q^E=2^u d-1\) with \(E\) odd, \(u=1,2\) and \(3\mid d\in D\). Work backwards from every endpoint. The preceding prime \(r\) and index \(j\), when possible, are uniquely determined by \(\operatorname{ord}_Q(2)/2=r^j\). Keep \(r\equiv2\bmod3\) and continue descending. Every \(r\mid a\) of this residue class, and each label \(j\le v_r(a)\), must occur. This finite test permits arbitrarily many missing values.

## The remaining cases with two missing powers of 3

Suppose \(D=\{3,3^h\}\), \(h\ge2\). Earlier work leaves \(h=2,3,5,7,9,13\). For **all six** and odd \(a\), the only possible prime divisor of \(a\) congruent to 2 modulo 3 is **5, with exponent at most one**. The only possible prime of this residue class with odd valuation in the seed is 11. It occurs precisely when \(5\mid a\). [Earlier exhaustive list](ternary-seed-obstruction.md)

Every endpoint here has \(E=1\). Its predecessor is a power of 3 and its base is non-Mersenne, since a Mersenne prime greater than 3 is 1 modulo 3. An odd proper exponent at this base has a predecessor with at least two distinct prime factors. Testing \(2d-1,4d-1\) for primality and order gives the following candidates. [Odd proper power factorization](uniform-component-exponents.md)

| \(h\) | Possible endpoints before testing companion factors | Extra endpoint's half-order |
|---|---|---|
| 2, 9, 13 | 11 | |
| 3 | 11, 107 | 53 |
| 5 | 11, 971 | 97 |
| 7 | 11, 8747 | 4373 |

The half-order of 11 is 5. Thus only \(5,53,4373\) can occur as parents congruent to 2 modulo 3, each at index one. Their own orders have 2-part greater than two, so the backward process ends. If \(4373\mid a\), then \(979553\equiv2\bmod3\) occurs exactly once in \(2^{4373}+1\). It is outside every endpoint list, so the final valuation would have to change and \(979553\mid a\), contrary to the parent list. The same argument with \(1553\mid2^{97}+1\) excludes \(97\mid a\) and the endpoint 971.

If \(53\mid a\), the seed contains \(p=28059810762433\), from \(2^{53}+1=3\cdot107\cdot p\). Its full exponent must be \(2^j\) because every missing value is a power of 3 and \(p\) is non-Mersenne. For \(j=0,1,2\) the first predecessor exceeds \(3^{13}\) and contains respectively 11, 5 or 17 exactly once, strictly smaller than itself. It cannot be a full component. For \(3\le j\le100\), the modular path replay finds either two different prime divisors, a prime dividing exactly once below the size of the component, or a repeated prime base before the path can reach \(3^{13}\). For \(j\ge101\), \(v_2(p^{2^j}-1)=j+6>106=\operatorname{ord}_p(2)\). After 106 single shifts the predecessor chain reaches a second multiple of \(p\), still above \(3^{13}\). This excludes 53 and its endpoint 107. It also follows that \(11\nmid a\), so \(5\mid a\) gives exactly one 11 in the seed. [Exact arithmetic replay](check_odd_seed_layers.py) · [Large-exponent return proof](uniform-component-exponents.md)
