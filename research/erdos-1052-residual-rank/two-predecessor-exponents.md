# The exponent of 3 with only one other missing predecessor

Let \(D\) be the distinct missing odd predecessors in a unitary perfect number, and \(B=v_3(n)\). If \(D\setminus\{3\}\) has at most one element, then

* \(B\le47\), or
* \(B>1{,}000{,}000\) is an odd prime.

No upper bound on multiplicities or on the exponent of 2 is assumed. This is a necessary condition. [Earlier bound on the other missing predecessor](missing-three-graph.md)

## Unbounded composite exponents

When \(B\ge48\), the single-predecessor classification and the preceding bound give \(D=\{3,d\}\) with \(d<2^{93}\). Every predecessor above this ceiling must therefore be a full component when its child is full. Each positive predecessor after \(3^B\) is smaller than \(3^B\). If it is a multiple of 3, it cannot be the full 3-component. If it is larger than a prime \(p\) which divides it exactly once, it cannot be any prime power.

For even \(B\ge60\) the first two predecessors are \((3^B+1)/2\) and \(3(3^{B-1}+1)/4\). Both exceed \(2^{93}\); the second is divisible by 3.

For odd composite \(B\ge61\) let \(l\mid B\) be an odd prime and put \(X=3^{B/l}\ge27\). The first predecessor is
\[
 (3^B+1)/4=((X+1)/4) L,\qquad L=(X^l+1)/(X+1).
\]
Both factors exceed one. Every common prime divides \(l\), since substitution of \(X=-1\) in the alternating quotient gives \(l\). If \(l\mid X+1\) then \(v_l(L)=1\) by lifting. Also \(L>l\). The product cannot be a prime power. This excludes all these composite exponents at once. The same factorization was used in the lead's single-predecessor case. [Earlier argument](https://github.com/Baseball6438/open-math-agents/blob/d9aca3ba0167a73103ae043d5226a07a97c4ff76/research/erdos1052/two-branches/DistinctParents.md)

## Finite certificate

For exponents from 60 through 1,000,000, the first verifier finds a forced predecessor above \(2^{93}\) that is a second multiple of 3 or has exact valuation one at a smaller prime. Below exponent 230 it uses ordinary integers. Thereafter it follows \(3^B\) modulo \(2^{256}\cdot3\prod_{5\le p\le101}p^2\), with the product over primes. Each odd-part operation debits its exact power of two from the remaining precision. No step with ambiguous precision is accepted. Every tested value exceeds \(3^B/2^{256}>2^{93}\), even if almost the entire precision was consumed.

The independent verifier rechecks all 78,481 prime exponents between 61 and one million using additive offsets. After a cumulative shift \(s\) the value is \((3^B+c)/2^s\). The next offset is \(c+2^s\), and the next cumulative shift is the valuation of \(3^B+c+2^s\). The second implementation calculates the dyadic residues and each odd-prime obstruction separately. [Finite verifier](two_predecessor_exponents.py) · [Independent prime-exponent verifier](two_predecessor_crosscheck.py)

## Exponents 48 through 59

Write \(a=v_2(n)\). For \(a\le74\), the multiplicities \(m_3,m_d\) of the two missing predecessors are each at most 11, since their distinct first-edge exponents cost at least \(1+\cdots+12=78>a+1\) for twelve births. The full power \(3^B\) is terminal because the missing predecessor 3 already consumes its prime. Cancelling the odd-part identity gives
\[
 B=v_3(2^a+1)+m_3+m_d v_3(d).
\]
The seed valuation is at most four, by lifting for odd \(a\). Thus \(27\mid d\), since \(4+11+2\cdot11<48\). Trace the actual integer \(3^B\) backwards. Every predecessor before the first obstruction is coprime to 3, hence cannot be \(d\) or 3. For each of the twelve exponents the first obstruction lies above 1000 and either has a smaller prime of exact valuation one while coprime to 3, or is a multiple of 3 not divisible by 27. It can be neither full nor missing.

For \(a\ge75\) the preceding graph bounds give \(d<2^{75},2^{73},2^{72}\) when \(B=48,49,50\text{ through }59\), respectively. At 48 the first predecessor above the cap has the coprime factors \((3^{16}+1)/2\) and \(3^{32}-3^{16}+1\). At 49 the preceding odd composite argument applies already to the smaller cap. Exact odd-part steps give an obstruction above \(2^{72}\) in each of the ten remaining cases.

Run both Python files with assertions enabled. The full Erdős finiteness question and the unbounded prime-exponent case remain open.
