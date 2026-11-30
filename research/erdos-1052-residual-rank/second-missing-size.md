# An explicit upper bound on the second-smallest missing predecessor

Let \(n\) be a unitary perfect number different from 6, 60, 90 and 87360. Let \(a=v_2(n)\), and let \(d_1<d_2<\cdots<d_s\) be its distinct missing predecessors. By the single-predecessor classification \(s\ge2\). Put \(C=2^{31}+4\). Then

\[
 d_2\le a\max\left(2^{207},\ 2\big((2^a+1) C^{\lfloor\sqrt{a+1}\rfloor}+1\big)\right).
\]

In particular, along any family with \(a\) tending to infinity, \(\log_2 d_2\le a+O(\sqrt a)\). The bound allows arbitrarily many different missing values and arbitrarily many components using any one of them.

To prove this, let \(H=\sum_{i=2}^s1/d_i\). Each missing value has at least one birth costing at least one of the \(a+1\) dyadic units in the odd shifts. Consequently \(H\le (s-1)/d_2\le a/d_2\). This suffices when \(H>2^{-207}\).

Otherwise the three-prefix result gives \(d_1\le C\), the exact component 3, and a unique component consuming the available factor of 3 in its shift. That component belongs to the ordinary prefix. Every birth \(q=2^j d_1-1\) from \(d_1\) must therefore be 1 modulo 3, and \(3\nmid d_1\). Thus all its distinct birth exponents \(j\) have the same parity. If there are \(m\) such births, their total cost is at least \(1+3+\cdots+(2m-1)=m^2\), and \(m\le\lfloor\sqrt{a+1}\rfloor\). [Three-prefix theorem](second-child-reduction.md)

Retain precisely the paths from 1 or \(d_1\). The remaining product \(M\) is greater than one. By telescoping the retained paths, \(M=A/B\) with positive integer numerator \(A\) and \(B=(2^a+1)d_1^m\). The unitary perfect identity ensures the power of two in \(A\) has nonnegative exponent. The path reciprocal estimate gives \(2H\ge1-1/M\ge1/(B+1)\). Combining this with \(H\le a/d_2\) proves the claim. For exactly two distinct missing values the leading factor \(a\) can be replaced by one. The argument supplies no uniform upper bound on \(a\). [Denominator and loss lemmas](other-register-mass.md)
