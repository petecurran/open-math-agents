# Which fixed primes can have unbounded exponents?

Let \(n\) be unitary perfect. An odd **full component** is \(q=p^{v_p(n)}\) with \(p\mid n\). Its predecessor is the odd part of \(q+1\). Write \(D\) for the predecessors greater than 1 that are absent from the full components, and \(K=\max(D\cup\{1\})\). Fix an odd prime \(p\), put \(t=\operatorname{ord}_p(2)\), and \(h=v_2(p^2-1)\).

**Theorem.** If \(q=p^E\) is full, then \(q<2^tK\) whenever either of the following conditions holds.

1. \(E\) has an odd prime divisor, except when \(E\) itself is prime and \(p+1\) is a power of two.
2. \(E=2^j\), \(j\ge1\), and \(h+j-1>t\).

In particular for every fixed non-Mersenne \(p\) there is the explicit bound

\[
 v_p(n)\ \le\ \max\{1,\;2^{\max(0,t-h+1)},\;\lfloor\log_p(2^t K)\rfloor\}.
\]

With bounded \(K\), an exponent tending to infinity at a fixed odd prime requires a Mersenne prime base and, eventually, odd prime exponents. The restriction holds for any number of distinct missing predecessors or births.

## A first predecessor with two prime divisors

Choose an odd prime \(\ell\mid E\), write \(X=p^{E/\ell}\), and factor \(X^\ell+1=(X+1)L\). The quotient \(L\) is odd and greater than \(\ell\). For example \(L\ge (X-1)X^{\ell-2}+1>\ell\) for \(X\ge3,\ell\ge3\). Thus the predecessor is \(A L\), where \(A=\operatorname{oddpart}(X+1)\).

If \(m=E/\ell\) is even, then \(p^m+1\equiv2\bmod8\) and \(p^m+1>2\). If \(m>1\) is odd, the quotient \((p^m+1)/(p+1)\) is odd and exceeds 1. Hence \(A=1\) occurs only for \(m=1\) and \(p+1\) a power of two.

Suppose \(A>1\). A common prime of \(A,L\) divides \(\ell\), by evaluating the alternating quotient at \(X=-1\). If \(\ell\mid X+1\), put \(u=X+1\) and expand \(\big((-1+u)^\ell+1\big)/u\). The constant term is \(\ell\), and all later terms are divisible by \(\ell^2\), including the final \(u^{\ell-1}\). Hence \(\ell\) divides \(L\) exactly once. Since \(L>\ell\), \(AL\) cannot be a prime power. It is a missing predecessor. Also \(2^{v_2(q+1)}\le p+1\), by parity of \(E\) and oddness of the alternating quotient. Thus

\[
 K\ge\frac{q+1}{2^{v_2(q+1)}}\ge \frac{q+1}{p+1}>\frac{q}{2^t},
\]

where \(p\mid 2^t-1\) gives \(p+1\le2^t\).

## A checkpoint divisible by the original prime

For \(E=2^j,\ j\ge1\), repeated difference of squares gives \(s=v_2(q-1)=h+j-1\). If \(s>t\), then each
\[
 x_i=1+(q-1)/2^i,\qquad 0\le i\le t,
\]
is odd, \(x_0=q\), and \(x_i\) is the predecessor of \(x_{i-1}\) because \(x_{i-1}+1=2x_i\). Also \(2^tx_t=2^t+q-1\) is divisible by \(p\). The integer \(x_t\) is greater than 1 and smaller than the full component \(q\), so it cannot be full. At the first absent \(x_i\), its preceding component is full and therefore \(K\ge x_i\ge x_t>q/2^t\).

If \(p=2^m-1\) is prime then \(t=m\), since every smaller \(2^i-1\) is strictly between 0 and \(p\). Here \(h=m+1\), so every even power-of-two exponent qualifies. Together with the first part this covers every even exponent at a Mersenne prime. The argument at general \(p\) uses the original component's own prime in the divisibility checkpoint. The factorization and initial dyadic chain extend the team's single-predecessor argument. [Baseball6438's proof](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md) · [General binary checkpoints](quarter-power-checkpoints.md)

## Consequence for multiplicity

If a missing value \(d\) occurs as predecessor \(m_d\) times, the unitary-perfect product identity implies \(m_d v_p(d)\le v_p(n)\) for every odd \(p\mid d\). Thus each missing value with any non-Mersenne prime factor has uniformly bounded multiplicity at fixed \(K\). In a fixed finite missing set in which every value has such a factor, the sum of the multiplicities is bounded as well. Finiteness of the whole numbers remains open.

The argument above is elementary. An exact arithmetic test checks the identities on finite ranges and the five known examples. [Replay script](component_exponent_obstruction.py)
