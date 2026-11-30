# The binary seed needs more than 25 quadrillion distinct prime factors in the sparse missing-predecessor family

Write \(S=2^a+1\), where \(a=v_2(n)>0\). Let \(D\) be the set of missing odd predecessors, \(m_d\) their multiplicities, \(t=\omega(S)\), \(v=\omega(\prod_{d\in D}d)\), and \(H=\max(\{0\}\cup\{v_3(d):d\in D\})\). Here \(\omega\) counts distinct prime divisors. The graph on the exact odd prime powers of \(n\) joins an ordinary full predecessor to its child. It is a union of finite paths. **The exact number of paths is \(\omega(S\prod D)\)**, at most \(t+v\).

To see this, take odd parts in the unitary product identity. Each ordinary edge cancels one full component. An ordinary parent can have at most one child because that child alone uses its entire prime valuation. Roots with predecessor 1 contribute one. After cancellation,
\[
\prod_{p^e\ {\rm terminal}}p^e=S\prod_{d\in D}d^{m_d}.
\]
Each terminal uses a different prime base and every path has one terminal. Each occurrence of a missing value starts a different path. In particular \(\sum_d m_d\le t+v\). [Terminal valuation identity](fermat-missing-predecessors.md)

If \(3\mid S\prod D\), the component \(3^B\), with \(B=v_3(n)\), is terminal. Therefore \(B=v_3(S)+\sum_d m_d v_3(d)\). At even \(a\), \(v_3(S)=0\); at odd \(a\), let \(s=v_3(a)\), so \(v_3(S)=s+1\). There are at least \(s-1\) distinct non-3 prime divisors of \(S\), in addition to 3, by the ternary layers (and \(t\ge1\) if \(s=0\)). Thus
\[
B\ \le\ v_3(S)+H(t+v)\ \le\ (H+1)t+Hv+1.
\]
The hypothesis permits any number of missing predecessors. It includes every \(n\) with \(3\in D\). [Ternary layer proof](ternary-supplier-count.md)

In the family with at most one missing value beyond 3, the previous theorem leaves only four known numbers and the case \(D=\{3,d\}\), \(d<2^{71}\), \(B>2^{60}\). Here \(H\le44\) and \(v\le45\) since every prime factor of \(d\) is at least 3. Consequently \(45t+1981\ge B\), forcing more than 25 quadrillion different prime divisors of \(2^a+1\) itself. If \(3\nmid d\), \(H=1\) gives \(2t+46\ge B\). If \(D=\{3,9\}\) and \(a\) is even, \(B\le2(t+1)\), so \(t\ge2^{59}\). These necessary counts concern the binary seed, in addition to the other result on primes occurring exactly once in the whole number. [Earlier classification](five-exclusion.md) · [Upper bound on the missing value](parity-birth-weight.md)
