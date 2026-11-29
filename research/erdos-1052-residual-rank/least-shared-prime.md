# How large can the least shared odd prime be?

Let \(n\) be any unitary perfect number other than 6, 60 and 87,360. Let \(C\) contain its shared odd primes, let \(P=\min C\), and write \(H=\sum_{p\in C}1/p\) and \(a=v_2(n)\). There are absolute constants \(c>0\) and \(K>0\) for which

$$H+1\ \ge\ c\log P,\qquad P\ \le\bigl(\log(a+3)\bigr)^K.$$

In particular, if the least shared prime tends to infinity in a family of solutions, the reciprocal sum of shared primes must also tend to infinity. The inequalities allow all shared-prime counts and all exponents. The proof gives no numerical value for \(c\) or \(K\).

## The non-Mersenne leaves have positive total weight

Use the forest from the [terminal argument](suppliers.md). For the leaves with \(x+1\) having an odd prime factor, define \(J=\sum_x2/(x+1)\). Every odd prime factor of such an increment lies in \(C\). The proof of the [finite forest bound](shared-prime-bound.md) gives the following slightly more general implication, with \(D=10^{11}\). If \(P\ge D\), then \(J>1/D\).

Indeed, the only uses of the reciprocal bound in those arguments were to exclude small shared primes and bound the total abundance of paths assigned to these leaves. The assumption \(P\ge D\) excludes the same small primes. The path at \(x\) costs at most \(1/(1-2/(x+1))\). If \(J\le1/D\), multiplying these bounds costs at most \(1/(1-1/D)\), which is smaller than the factor \((D-1)/(D-3)\) in the replay. The earlier supplier argument also uses only these two consequences. Thus the same contradiction applies. Small binary exponents are covered by forced closure exactly as before.

## A shifted-prime sieve bounds the same weight from above

Every leaf counted by \(J\) is at least \(2P-1\). The contribution of prime powers \(r^e\) with \(e\ge2\) therefore tends uniformly to zero as \(P\) tends to infinity. Indeed, summing \(2r^{-e}\) over all integers \(r\ge2\) and all \(e\ge2\) gives a convergent series. For all sufficiently large \(P\), the leaves that are themselves primes must supply more than \(1/(2D)\) to \(J\).

Put \(E=C\cup\{2\}\). If such a leaf is the prime \(r\), all prime factors of \((r+1)/2\) belong to \(E\). Let \(A(t)\) count all primes \(r\le t\) with this property. Write \(H(t)=\sum_{p\in C,\ p\le t}1/p\). Corollary 3 of Kevin Ford's *A Hardy–Ramanujan inequality for sifted sets* applies with shift \(+1\) and \(s=2\), uniformly over the set \(E\). Sum its estimate over the possible numbers of prime factors using the exponential series. The \(1/2\) from the prime 2 is absorbed in the absolute constant. This gives \(A(t)\ll t\exp(H(t))/\log^2 t\). [Ford, Lithuanian Mathematical Journal 61 (2021), Corollary 3](https://www.ford126.web.illinois.edu/wwwpapers/HR_shift.pdf)

For \(t\ge P\), Mertens' estimate over all primes gives

$$e^{H(t)}\ll \min\{e^H,\log(t)/\log(P)\}.$$

Partial summation bounds the prime leaves' weight by an absolute constant times

$$\int_P^\infty\frac{\min\{e^H,\log(t)/\log(P)\}}{t\log^2(t)}\,dt
 =\frac{H+1}{\log P}.$$

The identity follows by substituting \(u=\log t\) and splitting at \(u=e^H\log P\). Comparison with \(1/(2D)\) proves the first inequality for sufficiently large \(P\). Reducing the absolute constant \(c\) covers the bounded values of \(P\).

There are at most \(a+1\) odd components because each consumes at least one of the \(a+1\) binary valuations of their increments. Hence \(|C|\le a+1\). To bound \(H\), sum the reciprocals of all primes up to \((a+2)^2\), and bound the remaining contribution by \(|C|/(a+2)^2\). Mertens' estimate gives \(H\le\log\log(a+3)+O(1)\). The first inequality now gives the claimed absolute power of \(\log(a+3)\).

## A consequence for the number of suppliers of one prime

Fix \(b>0\), and let \(k_p\) count the components whose increments are divisible by \(p\). There is a constant \(P_b\) such that if \(P>P_b\), then \(k_p>p^b\) for at least one shared prime \(p\). Thus \(v_p(n)\ge k_p>p^b\) for this prime.

Choose an integer \(m>b+2\). Write \(x+1=2^u d\) at each non-Mersenne leaf. When \(d\) has at most \(m\) prime factors counted with multiplicity and \(x\) is prime, \((x+1)/2\) has at most \(m+1\) distinct prime factors. For each fixed count, Ford's Corollary 1 bounds their number up to \(t\) by \(O_m(t(1+\log\log t)^m/\log^2 t)\). Their reciprocals are summable by partial summation. The higher prime powers have a convergent reciprocal sum as above. Consequently these leaves contribute \(o_m(1)\) as \(P\) tends to infinity. [Ford, Corollary 1](https://www.ford126.web.illinois.edu/wwwpapers/HR_shift.pdf)

For every other leaf, charge it to the smallest prime \(p\) dividing \(d\). Then \(d\ge p^{m+1}\), so its weight \(2/(x+1)\) is at most \(p^{-(m+1)}\). At most \(k_p\) leaves can be charged to \(p\). If every \(k_p\le p^b\), the remaining weight is at most \(\sum_{j\ge P} j^{b-m-1}\), which tends to zero. This contradicts \(J>1/D\) and proves the assertion.

## Shared primes in every fixed reduced residue class

Fix a modulus \(m\) and a reduced residue \(b\). Write \(H_b\) for the reciprocal sum of the shared primes in that class. Then \(1+H_b\ge c_m\log P\) for some positive constant depending on \(m\).

To see this put \(\alpha=1/\varphi(m)\) and \(v=\log t/\log P\). Among all primes between \(P\) and \(t\) outside the given class the reciprocal sum is at most \((1-\alpha)\log v+O_m(1)\). This follows by taking logarithms in Mertens' product theorem for a fixed arithmetic progression. The finitely many primes dividing \(m\) are absorbed by the constant. Therefore \(e^{H(t)}\ll_m\min\{v,e^{H_b}v^{1-\alpha}\}\). Using the same partial summation as above, the integral is now at most a constant times

$$\frac1{\log P}\int_1^\infty \frac{\min\{v,e^{H_b}v^{1-\alpha}\}}{v^2}\,dv
 =\frac{H_b+1}{\alpha\log P}.$$

The integral splits at \(v=e^{H_b/\alpha}\). Comparing with the prime leaves' positive total weight proves the claim. [K. S. Williams, Mertens' Theorem for Arithmetic Progressions, Journal of Number Theory 6 (1974)](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

There is a restriction on exponents within each such class. Fix any integer \(T\ge0\). For all sufficiently large \(P\), the sum of \(1/p\) over shared \(p=b\bmod m\) with \(2^{T+1}\mid v_p(n)\) is at least \(c_{m,T}\log P\) with \(c_{m,T}>0\).

For each \(0\le j\le T\), choose a distinct odd prime \(\ell_j=1\bmod 2^{j+1}\) not dividing \(m\), and choose a residue of exact multiplicative order \(2^{j+1}\) modulo \(\ell_j\). These fixed choices exist by Dirichlet's theorem and cyclicity of the multiplicative group of a prime field. Intersect the original class with these prescribed residues by the Chinese remainder theorem. The resulting reduced class has shared reciprocal sum at least a positive constant times \(\log P\), up to an additive constant. If \(p\) is in this class and \(v_2(v_p(n))=j\le T\), its increment \(p^{v_p(n)}+1\) is divisible by \(\ell_j\). As soon as \(P>\max_j\ell_j\), each \(\ell_j\) is unshared and can be supplied by at most one component. Removing these at most \(T+1\) primes costs at most \((T+1)/P\). Absorb the additive constants by reducing \(c_{m,T}\) for sufficiently large \(P\).
