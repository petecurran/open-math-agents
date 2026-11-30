# Prime powers in the binary exponent force large missing predecessors

Let \(n\) be any unitary perfect number with \(v_2(n)=2t\), \(t\) odd. Let \(K\) be the maximum of 1 and all its missing odd predecessors. For every prime \(r\equiv5,7\bmod8\) dividing \(t\), write \(h=v_r(t)\). Then
\[
r^h<2K.
\]
If \(3\nmid n\), or the full power of 3 has no ordinary child, the stronger bound \(2r^h+1\le K\) holds. This conclusion permits arbitrarily many missing values and every multiplicity.

For each fixed \(K_0\), the exponents \(2t\) occurring with \(K\le K_0\) have **relative natural density zero among all integers congruent to 2 modulo 4**. Indeed, \(t\) avoids every prime \(r\equiv7\bmod8\) greater than \(2K_0\). Any finite set of such primes gives the upper density \(\prod_r(1-1/r)\) by the Chinese remainder theorem. The reciprocal sum over these primes diverges, so the finite bounds tend to zero. This density argument gives no finiteness conclusion. [Divergence theorem in mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html)

## Distinct witnesses in every prime layer

The underlying integer statement holds for every odd \(t\). Write \(S=2^{2t}+1\), and let \(W\) be the primes \(Q\equiv2\bmod3\) of odd valuation in \(S\). For each \(1\le j\le h\) there is a \(Q_j\in W\) with
\[
v_r(\operatorname{ord}_{Q_j}(2))=j,\qquad 4r^j\mid Q_j-1.
\]
There are **two** different such primes at each \(j\) if \(r\nmid S\) or \(r\equiv1\bmod3\). Distinct layers use different primes.

Let \(\pi=1+i\) in the Gaussian integers. For odd \(b\), put \(A(b)=N(\pi^b-1)\) and \(C(b)=N(\pi^b+1)\). Their product is \(2^{2b}+1\), since \(\pi^{2b}=(2i)^b\). Both are odd and their difference is a signed power of two, so they are coprime. Modulo 3 the pair \((A,C)\) is \((1,2)\) at \(b=1,3\bmod8\) and \((2,1)\) at \(b=5,7\bmod8\). This table follows from \(\pi^8=16\equiv1\bmod3\). For odd \(r\), the divisibilities \(A(b)\mid A(rb)\) and \(C(b)\mid C(rb)\) follow from the corresponding Gaussian differences and sums of odd powers. [Kernel-checked norm identities and table](GaussianSeedLayers.lean)

Take \(b=r^{j-1}t/r^h\). Multiplication by \(r\equiv5,7\bmod8\) interchanges the two residue classes of the table. The two coprime integer quotients \(A(rb)/A(b)\) and \(C(rb)/C(b)\) are therefore both 2 modulo 3. Their product \(L=(X^r+1)/(X+1)\), \(X=2^{2b}\), satisfies \(L\equiv r\bmod(X+1)\). Only \(r\) could have already been in \(X+1\). At least one quotient is coprime to \(r\) and gives a fresh prime \(Q\equiv2\bmod3\) of odd valuation. If \(r\nmid S\), both do; if \(r\equiv1\bmod3\), neither quotient can use \(r\) as its class-2 witness. As \(Q\ne r\), subsequent \(r\)-th power steps preserve its valuation. Its order has 2-part exactly 4 and divides \(4rb\), but does not divide \(4b\). This proves the exact \(r\)-adic index and distinctness.

## Passing from the witnesses to missing values

Every seed prime \(Q\in W\) is 1 modulo 4 and is terminal. If \(Q>2K-1\), it divides no missing value. Its full exponent is its odd seed valuation. Its predecessor \((Q^E+1)/2>K\) is a full power of 3 because the predecessor is divisible by 3. A proper odd power at the non-Mersenne base \(Q\) would have a mixed predecessor. Consequently \(E=1\) and \(Q=2\cdot3^B-1\), where \(B=v_3(n)\). This allows at most one such exceptional prime and none if there is no full power of 3 with an ordinary child. [Terminal identity](fermat-missing-predecessors.md) · [Odd-power obstruction](uniform-component-exponents.md)

Use the top layer \(j=h\). When it has two witnesses at least one is at most \(2K-1\). Every \(r\equiv7\bmod8\) has \(r\nmid S\) since \(4\nmid r-1\). The only remaining one-witness case is \(r\equiv5\bmod24\). If its witness is exceptional, \(r\mid Q-1\) gives \(3^B\equiv1\bmod r\). The quadratic character of 3 is negative at primes \(5\bmod12\), so \(B\) is even. The uniform exponent theorem at the Mersenne base 3 gives \(3^B<4K\) for every even \(B>0\). Hence \(Q<8K\). In all cases \(4r^h+1\le Q\) for a witness satisfying the needed bound.

## Consequence for the remaining sparse case

If \(D=\{3,9\}\) and \(v_2(n)=2t\) with odd \(t\), the prior result gives \(W=\{5\}\). No witness of order divisible by \(4r\) can be 5. Thus **every prime divisor of \(t\) is 1 or 3 modulo 8**. This strengthens the earlier positive upper density from the finite sieve to zero. [Unique seed prime](seed-factor-residues.md) · [Arithmetic checks](check_gaussian_layers.py)
