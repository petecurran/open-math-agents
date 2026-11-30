# The complete classification with two exceptional primes

Fix a prime \(\ell\). Suppose all but at most **two** odd prime divisors \(p\) of a unitary perfect number \(n\) have \(\operatorname{ord}_p(2)\mid 2\ell^t\) for a common \(t\ge0\). The complete list is

| Prime \(\ell\) | All possible \(n\) |
|---|---|
| \(2\) or \(3\) | \(6,60,90,87{,}360\) |
| Every prime \(\ell\ge5\) | \(6,60,90\) |

There is no bound on \(t\), on the two exceptions, or on the exponents of primes in \(n\). In particular, **every other unitary perfect number has at least three odd prime factors outside each such family of orders**. The proof uses the harmonic estimates and eleven numerical rows of the one-exception argument. Lean checks the prime-divisor tables and the individual layer estimates. The argument combining the estimates with the divisibility constraints below is a written proof. [One-exception theorem](one-exception-period.md) · [Numerical and arithmetic checks](prime_power_period.py) · [Lean head certificates](PrimePowerPeriodRows.lean) · [Lean layer estimates](PrimePowerPeriodLayer.lean)

For binary exponent \(a=\ell^h\), every prime of the seed \(2^a+1\) has order dividing \(2a\). Thus any exceptions in this case must lie outside the seed, and \(87{,}360\) drops out because its binary exponent is 6. If all but two outside orders divide some \(2\ell^t\), the only possibilities are \(6,60,90\).

Write \(F(x)=1+1/x\), \(a=v_2(n)\), and \(R(a)=2^{a+1}/(2^a+1)\). The product of \(F(p^{v_p(n)})\) over the odd primes of \(n\) equals \(R(a)\). Let \(P_\ell\) be the set of odd primes whose order divides some \(2\ell^t\). Call a prime simple when its exponent in \(n\) is one.

The exact estimates give the following strict upper bounds for the product of \(F(p)\) over any finite subset of \(P_\ell\):
\[
 U_2=1.712810,\qquad U_3=1.650573,\qquad U_\ell=32/21\quad(\ell\ge5).
\]
The two decimal constants here are exact rational upper bounds. When a given \(p\in P_\ell\) is absent or has exponent at least \(e\), we may multiply the bound by \(F(p^e)/F(p)\). To see this, apply the original bound after adjoining \(p\) and then replace its factor by the smaller one. Several different primes can be handled simultaneously.

Lean verifies the uniform product estimate for every finite set of tower primes and the lower bound $25/256$ for reciprocal mass outside the tower. The latter applies to every unitary perfect number beyond 6, 60 and 90. [Uniform product estimate](PrimePowerPeriodMass.lean) · [Outside mass theorem](PrimePowerPeriodEscape.lean)

## Why 3 and 5 must both be simple

The event's small-exponent theorem leaves only \(6,60,90\) if \(a<5\). Assume \(a\ge5\), so the odd abundancy is at least \(64/33\). In each row below the displayed upper bound would apply if the indicated prime were absent or had exponent at least two. Every entry is smaller than \(64/33\), as the exact verifier checks. Here \(3\in P_\ell\) for every \(\ell\), \(5\in P_2\), and \(7\in P_3\).

| \(\ell\) | If 3 is absent or repeated | If 5 is absent or repeated |
|---|---|---|
| 2 | \(U_2[F(9)/F(3)]F(7)F(11)\) | \(U_2[F(25)/F(5)]F(7)F(11)\) |
| 3 | \(U_3[F(9)/F(3)]F(5)F(11)\) | \(U_3F(11)F(13)\) |
| \(\ell\ge5\) | \(U_\ell[F(9)/F(3)]F(5)F(7)\) | \(U_\ell F(7)F(11)\) |

The exceptional factors in these bounds come from the two smallest available prime-power components. For example, in the middle row an exceptional \(5^e\) with \(e\ge2\) is at least 25, so it gives a smaller factor than an exceptional 13. We conclude that 3 and 5 are both simple. Since \(5+1\) supplies the only factor of 3 in \(2n\), neither the seed \(2^a+1\) nor any other shifted component can supply another 3. In particular \(a\) is even and at least 6.

## Odd \(\ell\)

For every odd prime \(q\mid 2^a+1\), the order of 2 divides \(2a\) and does not divide \(a\). Since \(a\) is even, that order is a multiple of 4. Thus no seed prime is in \(P_\ell\) for odd \(\ell\). The prime 5 is an exception, so the seed divides \(5x\), where \(x\) is the other exceptional prime power. Such an \(x\) must exist and \(x\ge13\), since the seed is at least 65 and divides \(n\).

For \(\ell\ge5\) the resulting abundancy is strictly less than
\[
 (32/21)F(5)F(13)=128/65=R(6),
\]
which excludes these primes \(\ell\). For \(\ell=3\), suppose \(a\ge8\). Since \(U_3F(5)F(200)<R(8)\), we have \(x<200\), hence \(2^a+1<1000\). The only possible even exponent is 8. Its seed is the prime 257, which would require \(x\ge257\).

It follows that \(a=6\) and \(65=5\cdot13\) supplies the two exceptional bases. The prime 7 is simple, because otherwise \(U_3F(5)F(13)F(49)/F(7)<R(6)\). The seed has supplied the only 5 in \(2n\), so 19 cannot be simple, since \(19+1=20\). Its order is 18, so \(19\in P_3\). If 13 had exponent at least two the upper bound would be \(U_3F(5)F(169)F(361)/F(19)<R(6)\). Thus 13 is also simple.

## The prime \(\ell=2\)

The primes \(17,257,641,65537\) all belong to \(P_2\), and each is 2 modulo 3. When present, each must have even exponent since a shifted odd power would supply an additional 3. Set
\[
 U'_2=U_2\prod_{p\in\{17,257,641,65537\}}F(p^2)/F(p).
\]
The smallest exceptional components that can occur are 7 and 13. The prime 11 cannot be simple because \(11+1=12\), and 17 belongs to \(P_2\). When either 7 or 13 is missing as a simple component, the upper bound becomes \(U'_2F(7)F(19)<R(6)\). Consequently both are simple. Even with both present, \(U'_2F(7)F(13)<R(8)\), giving \(a=6\).

Both remaining branches have simple components \(3,5,7,13\). Already \(F(3)F(5)F(7)F(13)=128/65=R(6)\). Any additional component would increase the product, leaving exactly \(2^6\cdot3\cdot5\cdot7\cdot13=87{,}360\). Conversely, direct multiplication verifies unitary perfection. Its exceptional primes are \(7,13\) for \(\ell=2\) and \(5,13\) for \(\ell=3\). The three smaller numbers work for every prime \(\ell\). [Lean verification of 87,360](VerifiedUnitaryExamples.lean) · [Event small-exponent theorem](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R2.lean#L527)
