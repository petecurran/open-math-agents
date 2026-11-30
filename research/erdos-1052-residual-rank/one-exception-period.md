# Common periods of twice a prime power, allowing one exceptional prime

For every prime \(\ell\), the unitary perfect numbers with the following property are **exactly \(6,60,90\)**. There is an integer \(t\ge0\) such that all but at most one of the odd primes \(p\mid n\) have \(\operatorname{ord}_p(2)\mid 2\ell^t\). Both the exceptional prime and \(t\) may depend on \(n\). Equivalently, every other unitary perfect number has at least two odd prime factors whose orders divide no number \(2\ell^t\). At \(87{,}360\) the bound of two is sharp. For \(\ell=2\) the two primes are 7 and 13, with orders 3 and 12.

Lean verifies the classification in both directions for every prime base. [Exact classification in Lean](PrimePowerPeriodOne.lean)

The written proof uses an exact finite computation. It uses @ubuwaits's event theorem that \(v_2(n)<5\) leaves only \(6,60,90\). [Upstream small-exponent classification](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R2.lean#L527) · [Exact verifier](prime_power_period.py)

Lean verifies the uniform product estimate for every finite set of tower primes and the lower bound $25/256$ for reciprocal mass outside the tower. The latter applies to every unitary perfect number beyond 6, 60 and 90. [Uniform product estimate](PrimePowerPeriodMass.lean) · [Outside mass theorem](PrimePowerPeriodEscape.lean)

## An upper bound over arbitrarily many orders

Let \(P_\ell\) consist of all odd primes \(p\) for which \(\operatorname{ord}_p(2)\mid 2\ell^j\) for some \(j\ge0\). For every finite \(S\subset P_\ell\),
\[
 \prod_{p\in S}(1+1/p) <
 \begin{cases}
 12/7 & \ell=2,\\
 119/72 & \ell=3,\\
 8/5 & \ell\ge5 .
 \end{cases}
\]
In particular all three upper bounds are strictly below \(7/4\).

Assign \(p\) to the least suitable \(j\). The layer \(j=0\) consists only of 3. For \(j\ge1\), put \(d=\ell^j\). When \(\ell\) is odd, minimality forces \(d\mid\operatorname{ord}_p(2)\). Because \(p-1\) is even, \(2d\mid p-1\). For \(\ell=2\), the order in this layer is exactly \(2d\), giving the same divisibility. All the layer primes divide \(2^{2d}-1\), so their product is smaller than \(2^{2d}\) and there are at most \(2d\) of them. In increasing order the \(i\)-th prime is at least \(2di+1\). Their total reciprocal mass is at most \(H_{2d}/(2d)\), where \(H_u=\sum_{i=1}^u1/i\).

The average \(H_u/u\) decreases with \(u\), and grouping the summands between powers of two gives \(H_{2^v}\le1+v\). From the first \(d\ge4096\), the successive steps \(2d\) are at least \(2^{13+k}\), \(k=0,1,\ldots\). Their combined reciprocal mass is at most
\[
 \sum_{k\ge0}\frac{14+k}{2^{13+k}}=\frac{15}{4096}.
\]
If \(\ell\ge32\) we can instead apply the bound from the very first positive layer, using \(2d\ge2^{1+5j}\). The mass outside \(\{3\}\) is at most \(\sum_{j\ge1}(2+5j)/(2\cdot32^j)=111/961\). A finite set with reciprocal sum \(s<1\) has product of its \(1+1/p\) factors at most \(1/(1-s)\), by multiplying \(1-1/p\) and applying the elementary inequality \(\prod(1-x_i)\ge1-\sum x_i\). Thus the full product is at most \((4/3)/(1-111/961)<8/5\).

For each prime \(\ell<32\), choose the largest power \(D=\ell^J<4096\). Every prime in the layers through \(J\) divides \(2^{2D}-1\). Those at least \(Y=2^{17}\) have number at most \(2D/17\), by bounding their product, and reciprocal sum at most \(2D/(17Y)\). For smaller primes compute the product \(A=\prod_{p<Y,\ p\mid 2^{2D}-1}(1+1/p)\). The verifier tests the exact rational number
\[
 U=\frac{A}{1-15/4096-2D/(17Y)} .
\]
It finds the primes by a sieve and modular powers. It independently verifies completeness by removing the listed prime divisors from \(2^{2D}-1\) and checking that the remainder is coprime to every integer from 2 through \(Y-1\), using block products and Euclid's algorithm. The bounds below are rounded upwards.

| \(\ell\) | \(D\) | Small primes counted | Upper bound on \(U\) |
|---:|---:|---:|---:|
| 2 | 2048 | 6 | 1.712810 |
| 3 | 2187 | 14 | 1.650573 |
| 5 | 3125 | 7 | 1.521005 |
| 7 | 2401 | 4 | 1.383226 |
| 11 | 1331 | 7 | 1.418366 |
| 13 | 2197 | 5 | 1.341912 |
| 17 | 289 | 5 | 1.338659 |
| 19 | 361 | 1 | 1.338670 |
| 23 | 529 | 3 | 1.367435 |
| 29 | 841 | 6 | 1.369701 |
| 31 | 961 | 1 | 1.339394 |

## The possible exceptional prime

Write \(a=v_2(n)\). The odd part of a unitary perfect number has unitary abundancy \(R(a)=2^{a+1}/(2^a+1)\), increasing with \(a\). Each odd component \(p^e\) contributes \(1+1/p^e\le1+1/p\). It suffices to exclude \(a\ge5\), where \(R(a)\ge64/33\).

* For \(\ell\ge5\), an exceptional prime is at least 5 because \(3\in P_\ell\). Even after allowing its factor, the abundancy is smaller than \((8/5)(6/5)<64/33\).
* For \(\ell=2\), both 3 and 5 belong to \(P_2\). With no exception, or an exception of at least 11, the upper bound is \((12/7)(12/11)<64/33\). Hence the exception must be 7. Now \((12/7)(8/7)<128/65=R(6)\), leaving \(a=5\). The seed \(2^5+1=33\) forces 11 to divide \(n\). The order of 2 modulo 11 is 10, giving a second exception.
* For \(\ell=3\), an exception other than 5, if present, is at least 7. Then the upper bound is \((119/72)(8/7)<64/33\). With 5 present, \((119/72)(6/5)<256/129=R(7)\), leaving \(a=5,6\). The former forces 11, of order 10. The latter forces 13 from \(2^6+1=65\), of order 12. Both primes lie outside \(P_3\).

The seed \(2^a+1\) divides \(n\) because it is an odd factor of the product for \(\sigma^*(n)=2n\). Conversely, 6, 60 and 90 are unitary perfect by direct multiplication. Their odd primes are among 3 and 5, and retaining 3 suffices with \(t=0\).

The same argument gives a quantitative statement without an exception-count hypothesis. For every other unitary perfect number and every prime \(\ell\),
\[
 \sum_{\substack{p\mid n,\ p\ {\rm odd}\\p\notin P_\ell}}\frac1{p^{v_p(n)}}>\frac{25}{256}.
\]
Indeed the factors outside \(P_\ell\) must multiply to more than \((64/33)/(7/4)=256/231\). The product bound in terms of reciprocal sum then gives the displayed inequality.
