# Restrictions on the prime divisors of the depth-nine cofactor

Assume a unitary perfect number has exactly one repeated odd prime, 17, that 11 divides it, and that \(e=v_{17}(n)=512m\) with \(m\) odd. Write \(N=(17^{512}+1)/2\). The following three conclusions hold simultaneously.

* For **every** prime divisor \(q\) of \(N\), the integer \(q+1\) has an ordinary prime divisor greater than 128,000.
* For **some** prime divisor \(q\) of \(N\), the integer \(q+1\) has an ordinary prime divisor greater than \(10^{14}\).
* The components belonging to all \(q\mid N\) together supply **at most 488 copies of 17**. Other components must supply at least \(e-488\), hence at least 24 when \(e=512\).

An ordinary prime here is an odd prime other than 17. The earlier [depth-nine event work](https://github.com/lefttosolve2/open-math-agents/pull/107737) and the team brief consider a uniform bound on the binary exponent. The three conclusions above give necessary conditions for that open case. They strengthen the earlier 503 bound under the extra assumption that 11 occurs.

## The form of a prime divisor

Since \(m\) is odd, \(N\) divides the increment \(17^e+1\) and hence divides \(n\). It is odd and coprime to 17. Under the hypothesis it is therefore squarefree. The multiplicative order of 17 at any \(q\mid N\) is 1024, giving \(q=1\bmod1024\). In particular, \(q\) is neither 3 nor 11. No ordinary prime other than 11 is 2 modulo 3, since 11 has already supplied the unique copy of 3.

Call an ordinary prime divisor of \(x+1\) a child of \(x\). An ordinary prime can have only one parent among all component increments because the odd part of their product equals the odd part of \(n\). The [single-repeat proof](unique-repeat.md) forces the components 3, 7, 11, 13, 31, 43, 61, 67 and 103, as well as \(a=v_2(n)\ge100\). The shifts of 11, 13, 43, 103 and 61 have already supplied 3, 7, 11, 13 and 31 respectively. Every child of \(q\) is distinct, is 1 modulo 3 and lies outside those five spent primes. Children of different divisors of \(N\) are disjoint, and none itself divides \(N\), since the component \(17^e\) already supplies every prime divisor of \(N\).

Write \(q+1=2\,17^j D\), where \(D\) is a squarefree product of children. Reduction modulo 3 gives even \(j\). Modulo 512 we have \(17^jD=1\), so \(D=1\bmod32\). The powers of 17 modulo 512 have period 32 and exhaust the residues equal to 1 modulo 16. Let \(j_0\) be the exponent modulo 32 selected by \(17^{j_0}D=1\bmod512\). Since \(17^{1024}=1\bmod q\) and \(2D17^j=1\bmod q\), we obtain

\[
q\mid (2D17^{j_0})^{32}-1.
\]

This necessary condition can be tested by a gcd with \(N\) without knowing its factorization.

## A child above 128,000 for every divisor

Set \(K=128000\). No integer \(q>1\) at most \(K\) and equal to 1 modulo 1024 divides \(N\), by direct division. Run the abundance forest with supplier 11, \(a\ge100\), \(e\ge512\), up to \(K\). In any surviving forest the children of a divisor \(q\mid N\) that lie below the cutoff must be roots, since their only parent lies above it. If all children lie below the cutoff, \(D\) is a subset product of roots from a single forest. There are 18,678 surviving forests and 53,752 distinct subset products equal to 1 modulo 32. Every corresponding gcd in the displayed test is one, including the empty product. [Exact replay](depth_nine_forest.py)

## A larger search without the abundance bound

Put \(B=10^{14}\). Build a set of possible children at most \(B\) in increasing order. Include 43, 61, 67 and 103 explicitly because their increments can use the already spent primes. For every other candidate \(x\), require that it be prime, 1 modulo 3, and outside the five spent primes, and that its shift have the form

\[
x+1=2^u17^v\prod r_i,\qquad u\ge1,\quad v\ge0,
\]

with distinct previously admitted primes \(r_i\). Every genuine child passes by induction on its value. Distinct branches may share descendants in this larger search, so the set can include extra candidates. The implementation generates the squarefree products by their largest prime and emits the possible new parents in increasing order. The small control factors the shift of every prime up to one million by trial division and checks that both algorithms produce the same set. Admitting a composite that passes a primality filter would only enlarge this upper set. [Generator and modular arithmetic](successor_pool.cpp)

There are 256,398 admitted primes. For all squarefree products \(D\le(B+1)/2\) of these primes with \(D=1\bmod32\), the displayed gcd test again gives one in all 83,522 cases. Any actual \(D\) at most this threshold has all its prime factors in the generated set. Consequently, for **every** \(q\mid N\),

\[
q\ge B\,17^{v_{17}(q+1)}.
\]

A base-2 Fermat witness proves \(N\) composite. Under the squarefreeness hypothesis it thus has at least two distinct prime divisors. Multiplying the lower bounds and using the exact integer comparison \(N<B^2 17^{490}\) yields \(\sum_{q\mid N}v_{17}(q+1)<490\). This sum is even, proving the claimed maximum 488. Taking the 17-adic valuation of the unitary identity gives the asserted lower bound on contributions from all other prime-power components.

## A child above one hundred trillion

Write \(S\) for the generated set and \(M=2\,17^{512}\prod_{r\in S}r\). If all children of a given \(q\mid N\) are at most \(B\), then \(q+1\mid M\). Indeed \(q+1\) has a single power of 2, each child occurs once, and \(17^j\le q+1\le N+1<17^{512}\).

The Jacobi symbol \((21/N)=-1\), so at some prime \(q\mid N\) the discriminant 21 is a quadratic nonresidue. In the quadratic field extension of the field of \(q\) elements, the roots of \(X^2-5X+1\) are exchanged by Frobenius and have product one. Either root \(z\) therefore satisfies \(z^{q+1}=1\). If \(q+1\mid M\), then \(V_M=z^M+z^{-M}=2\bmod q\). The integer trace is computed modulo \(N\) by doubling, starting at \(V_0=2,V_1=5\), using \(V_{2k}=V_k^2-2\) and \(V_{2k+1}=V_kV_{k+1}-5\). The 11,070,077-bit exponent gives \(\gcd(V_M-2,N)=1\). Hence the selected divisor has a child larger than \(B\).

Run `python3 depth_nine_forest.py` from this directory with assertions enabled, a C++17 compiler and the GMP development libraries. The arithmetic certificates do not require an external factor database.
