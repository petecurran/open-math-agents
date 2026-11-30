# Counting odd exponents through the orders of their seed primes

For a unitary perfect number \(n\), let \(a=v_2(n)\). A full odd component is \(p^{v_p(n)}\) for \(p\mid n\). Its predecessor is the odd part of one more than the component. Let \(K(n)\) be the largest predecessor greater than one that is absent from the full components, with default value one. For \(K\ge1\), let \(\mathcal A_K\) be the set of **distinct odd exponents** \(a\) that occur with \(K(n)\le K\).

For every fixed \(K\) and \(\sigma>1/2\),
\[
                 \sum_{a\in\mathcal A_K}a^{-\sigma}<\infty .
\]
More precisely,
\[
 \#(\mathcal A_K\cap[1,X])\le X^{1/2}\exp\!\big(O_K(\sqrt{\log X})\big).
\]
These bounds cover arbitrary prime powers and arbitrary products in \(a\). The argument permits any missing set and every multiplicity. Even if \(K(n)\le(\log a)^\beta\) grows with \(a\), the number of such odd exponents through \(X\) is at most
\[
           X^{\max(1/2,\ 1-1/(2\beta))+o(1)} \qquad (\beta>0).
\]
Finiteness of the full set of unitary perfect numbers remains open.

## Either a direct prime or a larger prime in the same exponent

Put \(S=2^a+1\). Fix a prime \(r>4K+3\) dividing the odd integer \(a\). The number \((2^r+1)/3\) is 3 modulo 8, and 3 does not divide it since \(r>3\) is prime. Every prime dividing \(S\) is 1 or 3 modulo 8 by quadratic reciprocity, since \(-2\) is a square modulo that prime. Some \(q\equiv3\bmod8\) therefore occurs with odd valuation in \((2^r+1)/3\). It has \(\operatorname{ord}_q(2)=2r\) and \(q\ge2r+1\). The other possible orders of 2 are 1, 2 and \(r\), all excluded by \(q>3\) and \(2^r\equiv-1\bmod q\).

If its valuation in \(S\) becomes even, lifting from \(r\) to \(a\) gives \(q\mid a\). Otherwise, since \(q>K\), the exact exponent \(E=v_q(n)=v_q(S)\) is odd. This valuation equality follows by cancelling the full predecessors in the unitary-product identity. The factor \(q\mid S\) makes the component terminal, and \(q\) divides no missing value. Also \(3\mid S\), so the full power of 3 cannot be the predecessor of any odd component. [Terminal valuation identity](fermat-missing-predecessors.md)

The predecessor \(x=(q^E+1)/4\) exceeds \(K\), so it is full. If \(q\equiv11\bmod24\), then \(3\mid x\), contradicting terminality at 3. Hence \(q\equiv19\bmod24\). An odd proper exponent at a non-Mersenne prime has a predecessor with two different prime divisors. Here \(q>3\) is 3 modulo 8, so it is non-Mersenne. Thus \(E=1\) and \(x=(q+1)/4\equiv2\bmod3\). The predecessor \(d\) of \(x\) is divisible by 3 and is missing by the same terminality. For some \(s\ge3\),
\[
             q+5=2^s d,\qquad 3\mid d,\qquad d\le K .
\]
Neither of the two descent steps assumes a bounded number of other missing predecessors. [Odd proper exponent obstruction](uniform-component-exponents.md)

## How many primes can pass the direct test?

Let \(G_K\) contain the odd primes at most \(4K+3\) and every prime \(r\) for which there is a prime \(q\) with order \(2r\) and the displayed shape. Write \(M=\max(5,d)\). For nonnegative \(I,J\) with \((I+1)(J+1)>2r\), we have
\[
                       q\le 2^I M^J.
\]
Indeed, the \((I+1)(J+1)\) positive integers \(2^i5^j d^{J-j}\) are distinct. Their valuations at 3 distinguish \(j\), then their powers of 2 distinguish \(i\). Modulo \(q\) each equals \(d^J2^{i+sj}\), so they occupy at most \(2r\) residues. Two coincide modulo \(q\), which bounds \(q\) by the largest integer in the rectangle. [Full Lean proof of the rectangle inequality](SeedShapeRank.lean)

For \(r\le Y\), take \(I=J=\lfloor\sqrt{2Y}\rfloor\). Since \(q+5\le2q\) and \(d\ge1\), this gives \(s\le1+I\log_2(2\max(5,K))\). For fixed \(d,s\), the number \(q=2^s d-5\) determines at most one \(r\) by its order. Thus, with absolute implied constant,
\[
       \#(G_K\cap[1,Y])\ll \min\{Y,\,K\log(2K)\sqrt{Y}\}\qquad(Y\ge2).
\]
In particular the largest prime divisor of any \(a\in\mathcal A_K\) belongs to \(G_K\). This bound applies to primes of either nonzero residue class modulo 3.

## Counting the whole exponent

For each prime divisor \(r\notin G_K\) of \(a\), the first part gives a larger prime \(q\mid a\) with \(\operatorname{ord}_q(2)=2r\). Choose one, and give every divisor in \(G_K\) no successor. These directed edges on the prime divisors of \(a\) form disjoint paths ending at primes \(p\in G_K\). Each \(q\) has at most one preceding prime, determined by \(\operatorname{ord}_q(2)/2\). An endpoint and a path length therefore specify the whole path.

For each \(p\in G_K\), repeatedly take the half-order predecessor as long as it is an odd prime. The primes in this list decrease by a factor of at least two. For an upper bound, permit arbitrary subsets of the list, arbitrary positive multiplicities at the chosen primes, and all endpoints independently. Overlaps in this enlarged collection only overcount. For \(\sigma>0\) the product of the geometric factors of the possible predecessors of any one endpoint is bounded uniformly by
\[
                  C_\sigma=\prod_{j\ge0}(1-(3\cdot2^j)^{-\sigma})^{-1}<\infty ,
\]
since the same list read upwards starts at a prime at least 3 and doubles at each step. Applying the finite product bound first and then monotone convergence gives
\[
    \sum_{a\in\mathcal A_K}a^{-\sigma}
      \le \prod_{p\in G_K}\left(1+C_\sigma\,\frac{p^{-\sigma}}{1-p^{-\sigma}}\right).
\]
Partial summation proves convergence for \(\sigma>1/2\). At \(\sigma=1/2+\delta\), \(0<\delta\le1/4\), \(C_\sigma\le C_{1/2}\) and the logarithm of the right side is \(O_K(1/\delta)\). Taking \(\delta=1/\sqrt{\log X}\) proves the stated counting bound.

For the growing cutoff, fix \(1/2<\sigma<1\) and put \(H=K\log(2K)\). Splitting the sum over \(G_K\) at \(H^2\) and using the two bounds for its counting function gives \(\sum_{p\in G_K}p^{-\sigma}\ll_\sigma H^{2(1-\sigma)}\). Take \(K=\max(1,\lceil(\log X)^\beta\rceil)\). The logarithm of the product is \(o(\log X)\) whenever \(2\beta(1-\sigma)<1\). Letting \(\sigma\) tend to the stated threshold proves the last assertion.
