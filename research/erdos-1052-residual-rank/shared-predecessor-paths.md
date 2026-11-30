# A bound after deleting every path through one missing predecessor

For a unitary perfect number let its odd components be the exact prime powers \(q=p^{v_p(n)}\), and put \(a=v_2(n)\). Draw an edge from the odd part of \(q+1\) to \(q\). For an odd integer \(d\ge3\) that occurs as a predecessor and is absent as an exact component, let \(C_d\) contain **all** components reachable from \(d\). For any prime \(b\), let \(P_b\) consist of the odd primes whose order of 2 divides some \(2b^t\).

For every unitary perfect number beyond 6, 60, 90, the reciprocal sum of the exact odd components outside \(C_d\) whose prime base lies outside \(P_b\) exceeds **1/90**. If \(d=3\), it exceeds **1/27**. The number of children, their path lengths, and the other missing predecessors are unrestricted. Every predecessor with two or more distinct children is missing, so this includes all shared predecessors. In particular there is such a component below \(90(a+1-m)\), or \(27(a+1-m)\) for \(d=3\), where \(m\) is the number of direct children. There are at most \(a+1\) odd components in total, since every shift uses at least one power of two.

There is also a quantitative result for arbitrarily many missing predecessors. Let \(D\) be their set of distinct values, put \(H=\sum_{e\in D,\ e\ne3}1/e\), and suppose \(3^9\mid n\) and \(a\ge9\). If \(H\le1/3000\), then six exact simple components are compulsory:
\[
 5,\ 7,\ 11,\ 13,\ 19,\ 31.
\]
In particular the paths include \(3\to5\to19\), \(3\to11\), \(1\to7\to13\), and \(1\to31\). If exactly one missing predecessor differs from 3 and any of these six components is absent, that predecessor is below 3000.

The earlier six-component calculation arose from the team's single-predecessor case. @Baseball6438 has since classified that entire case as 6, 60, 90, 87,360. The bounds here allow arbitrary additional missing predecessors and use no single-predecessor classification. [Team's classification](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md)

## Bounding paths

Write \(F(x)=1+1/x\). Their total product is \(R(a)=2^{a+1}/(2^a+1)\). The event's small-exponent theorem gives \(a\ge5\) beyond the stated three examples. The odd-part identity is \((2^a+1)\prod_q \operatorname{odd}(q+1)=\prod_q q\). Each full component has at most one child. If \(p\mid d\), the component with base \(p\) has no child, since the shift with predecessor \(d\) already consumes part of its valuation, and \(d\) differs from the full power. Its exponent is at least \(m v_p(d)\), increased by one for \(p=3\) and odd \(a\). If \(m=1\) and \(d=p^t\) is missing, the full exponent is at least \(t+1\). It cannot itself be a direct child of \(d\). Distinct direct children have distinct positive first-edge exponents, so \(a+1\ge m(m+1)/2+1\).

A path starting at \(x\) contributes at most \(W(x)=(x+1)/(x-1)\), even with all its factors included. Minimal successors give the sequence \(2^j(x-1)+1\), whose product telescopes. For components below 16384 the verifier replaces this bound by trial division and a descending computation. An impossible component contributes at most one (the path is absent). At a possible component it charges \(F(x)\) unless its prime is certified in the tower. It then maximizes over stopping, all possible immediate children below the cutoff, and the unrestricted \(W\) of the first candidate above the cutoff. A component whose base divides \(d\) always stops. Tower membership deductions need only positive witnesses \(2^{b^j}\equiv\pm1\pmod p\).

For the first twelve birth exponents take the product of the largest \(m\) bounds, or all twelve when \(m\ge11\). For larger exponents the excess \(W(2^kd-1)-1\) is at most \(2/((d-1)2^k)\). A list of nonnegative excesses with sum at most \(s<1\) has product of its factors at most \(1/(1-s)\). This accounts for every unexamined birth.

Multiply the result by the verified tower cap. A tower prime with forced exponent \(e\) changes this cap by the factor \(F(p^e)/F(p)\), by adjoining the prime before applying the cap. For \(d=7,b=2\) and odd \(a\), at least one of 3 and 5 is absent or repeated, since a simple 5 and the seed would both pay a 3. Both primes belong to this tower. [Tower cap and proof](PrimePowerPeriodMass.lean)

For odd \(3\le d\le23\) the exact verifier computes 726 rational inequalities over the three tower categories, two parities, and eleven multiplicity ranges. Its last range allows arbitrary \(m\ge11\), using the exponent and budget lower bounds at 11. In every row its upper bound on the union product is below \((1-c)R(a)\) for the asserted constant \(c\). For \(d\ge25\), the union product is at most \(1.712810/(1-2/24)<(1-1/90)R(5)\). The complementary components must therefore have reciprocal mass exceeding \(c\).

## Six required components with other missing predecessors present

Retain only paths starting at 1 or 3. Since \(3^9>16384\), their components below 16384 cannot be divisible by 3. If a retained component below this cutoff is 2 modulo 3, its predecessor is divisible by 3 and smaller than the component. It must therefore be the initial register 3. Such a component is prime: for a nontrivial odd exponent of an odd prime, the odd quotient \((p^e+1)/(p+1)\) exceeds three and cannot divide \(3\cdot2^k\). Start from all roots \(2^k-1\) and \(3\cdot2^k-1\). The first family may use only odd \(k\ge3\), since 3 is absent and even \(k\ge4\) gives two nontrivial coprime factors. Use the same path bound, now charging all factors. An absent component is forbidden everywhere. A compulsory component excludes all other powers of its prime, and any edge between compulsory components fixes the unique child of its parent.

In the following table each quoted product bound is rounded up. All are below \((1-2/3000)R(9)\). In the first three rows no component is assumed compulsory. In the last three rows use the first three conclusions.

| Hypothetically absent | Upper bound for paths from 1 and 3 |
|---|---:|
| 5 | 1.723244 |
| 7 | 1.707472 |
| 13 | 1.961384 |
| 11 | 1.897623 |
| 19 | 1.977259 |
| 31 | 1.994574 |

For the removed paths let their product be \(M\). Each branch starting at \(2^k e-1\) contributes at most \((1-2/(2^ke))^{-1}\). Multiplication of the reciprocal lower bounds gives \(1-1/M\le2H\), since distinct children of a register have distinct first exponents. Thus the retained paths must contribute at least \((1-2H)R(a)\). Under the stated hypothesis this contradicts each omission row. [Distinct-predecessor product bound](https://github.com/Baseball6438/open-math-agents/blob/d9aca3ba0167a73103ae043d5226a07a97c4ff76/research/erdos1052/two-branches/DistinctParents.md)

Run the standalone Python certificate with assertions enabled. The complete path bound and six forced components are computer-assisted written results. The full finiteness problem remains open. [Exact verifier](shared_predecessor_paths.py)
