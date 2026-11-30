# The large 3-component has a simple prime predecessor

For an odd integer \(B\ge3\), \(P=(3^B+1)/4\) is never an integer power of exponent greater than one. Hence if \(3^B\) is a full component of a unitary perfect number, then its predecessor is either a prime occurring to exponent one in \(n\), or a missing value. If \(P\) is prime but absent from \(n\)'s full components, it belongs to the second alternative.

In particular every additional example with at most one missing predecessor other than 3 would require **two primes simultaneously**, \(B>2^{60}\) and \(P=(3^B+1)/4\). In this case \(P>2^{75}\) exceeds the known ceiling for missing values, so the edge \(P\to3^B\) is compulsory. The order of 3 modulo \(P\) is \(2B\), hence \(P\equiv1\bmod 2B\). Indeed \(3^B\equiv-1\bmod P\), the only possible orders are 2 and \(2B\), and order 2 would give \(P\mid4\). Also \(P\nmid2^a+1\) since its whole valuation is used by \(3^B+1\). [Bounded-exponent exclusion](five-exclusion.md) · [Uniform missing-value ceiling](all-three-mass.md)

## Perfect powers

Write \(B=2t+1\), \(t\ge1\). The case of odd exponents is a special case of Ljunggren's result on \(3x^2+1=4y^m\), taking \(x=3^t\). For this restricted \(x\) the argument below also gives a short direct proof. [Dąbrowski, Günhan and Soydan, introduction and reference 18](https://arxiv.org/pdf/2001.04736)

If \(P=y^2\), the positive odd numbers \(2y-1,2y+1\) are coprime and have product \(3^B\). The smaller must be 1, giving \(B=1\). If \(P=y^3\), then \(4y^3\equiv1\bmod9\), impossible because the cubic residues modulo 9 are \(0,1,-1\).

It remains to exclude \(P=y^\ell\) for primes \(\ell\ge5\). In the Eisenstein integers take \(\alpha=(1+3^t\sqrt{-3})/2\). Its norm is \(P\) and \(\alpha+\overline\alpha=1\). Thus the two factors of \(y^\ell\) are relatively prime. Unique factorization makes \(\alpha\) a unit times an \(\ell\)-th power, and the unit can be absorbed since the six units form a group of order 6. Write \(\alpha=z^\ell\) with \(z=(u+v\sqrt{-3})/2\) for integers \(u,v\) of the same parity. The Eisenstein ring is norm-Euclidean: rounding the two real coordinates in its triangular lattice gives norm of the error at most \(3/4<1\).

Since \(3\nmid N(\alpha)\), also \(3\nmid u\). Equating the coefficients of \(\sqrt{-3}\) gives
\[
 2^{\ell-1}3^t
 = v\left(\ell u^{\ell-1}+\binom{\ell}{3}u^{\ell-3}(-3v^2)+\cdots\right).
\]
The parenthesis is nonzero modulo 3, so \(3^t\mid v\), and the equation shows \(v\ne0\). Hence \(N(z)=(u^2+3v^2)/4\ge(1+3^{2t+1})/4=P>1\). This contradicts \(N(z)^\ell=P\).
