# Spacing of exact powers along any ordinary path

Suppose two full powers \(x=u^e>y=v^e>1\), \(e\ge2\), lie on the same ordinary path of a unitary perfect number and the total binary shift from \(x\) backwards to \(y\) is \(H>0\), divisible by \(e\). Then
\[
y^{e-1}<2^H,\qquad x\ge y^e.
\]
For distinct exact components the second inequality is strict, since equality would give the two components the same prime base. The result permits any other components or missing predecessors. [Lean proof](SquarePathSpacing.lean)

The exact backwards ceiling identity gives \(2^H y=x+c\) with \(0<c<2^H\). Set \(m=2^{H/e}\). The difference \((mv)^e-u^e\) is at least \((mv)^{e-1}\) and less than \(m^e\). Therefore \(v^{e-1}<m\), giving the first inequality. If \(u<y\), then \(u^e\le(y-1)y^{e-1}\le(y-1)2^H\), contradicting the strict ceiling. This gives the second inequality. In particular, among squares on a path, the subsequence at each parity of the cumulative binary shift grows at least by repeated squaring.

## A uniform bound for every small prime base

Let \(q=p^{2^j}\) be full, with \(3\le p<2^{71}\) and \(j\ge178\). **A missing predecessor occurs within the first 179 consecutive backwards single shifts, and is greater than \(q/2^{179}\).** Consequently if every missing value is at most \(2^{71}\), every such dyadic exponent is at most \(2^{177}\). The conclusion also applies to arbitrarily many missing values.

Write \(q_i=1+(q-1)/2^i\). The elementary lifting formula \(v_2(q-1)=v_2(p^2-1)+j-1\ge j+2\) ensures the shifts through \(i=179\) exist and \(q_i\equiv1\bmod4\) for \(0\le i\le178\). If no missing value occurs, these are all full. At each index through 178 a nonsquare proper prime power would have odd exponent greater than one. A non-Mersenne base then has a mixed predecessor, contrary to fullness at the next index; an odd power of a Mersenne base is 3 modulo 4. Thus each \(q_i\), \(0\le i\le178\), is prime or square. As all these values exceed \(\sqrt q\), no two squares can occur at the same shift parity. Index zero already uses the even parity, leaving at most one square in indices 1 through 178. [Odd-power predecessor factorization](uniform-component-exponents.md)

For each odd prime \(\ell\) having 2 as a primitive root and \(\ell-1\le178\), if \(q\not\equiv1\bmod\ell\) then \(2^i\equiv1-q\bmod\ell\) for some \(1\le i\le\ell-1\). Thus \(\ell\) divides \(q_i\); since \(q_i>\ell\), it is the unique remaining square. A second different \(\ell\) would force a second square or two distinct bases of the same full prime power. If \(2(\ell-1)\le178\), the first \(\ell\) already occurs at two distinct indices, so no exception is possible. For all covered nonexceptional \(\ell\), the residue of \(p\) must belong to the 2-primary multiplicative subgroup modulo \(\ell\).

The finite checker uses the eligible primes with \(v_2(\ell-1)\le2\), enumerates the subgroup by modular powering and allows every possible single exception. It lifts all odd candidate bases by the Chinese remainder theorem and discards a representative only when it exceeds the stated ceiling or violates another residue. Every exception choice leaves just 1. No primality assumption on the enumerated bases was needed. Hence the supposed complete run must encounter a missing predecessor. [Exact arithmetic replay](check_dyadic_spacing.py)
