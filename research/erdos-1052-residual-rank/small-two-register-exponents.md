# The small 3-exponents with only one other missing predecessor

Suppose \(n\) is unitary perfect and at most one missing predecessor differs from 3. Apart from \(6,60,90,87360\), the following alternatives exhaust the possible values of \(B=v_3(n)\):

\[
 B\in\{2,3,5\}\qquad\text{or}\qquad B\text{ is an odd prime greater than }2^{60}.
\]

The two alternatives are necessary conditions. The larger one already forces more than \(9\cdot10^{31}\) decimal digits. The result here excludes every \(B\) from 4 through 47 except 5, with no restriction on \(v_2(n)\). [Large-exponent certificate](sixty-bit-three-exponents.md)

## Why there are finitely many cases to test

The classification with at most one missing predecessor gives the four displayed exceptions. Every other number under consideration has exactly \(D=\{3,d\}\). Thus \(3\mid n\), and 3 itself cannot be the full 3-component, so \(B\ge2\). Each missing \(e\) is the odd part of \(q+1\) for some full component \(q\). Its prime factors cannot support any nonterminal components. Indeed if a full \(p^E\) were the predecessor of another component, its entire valuation \(E\) would already be used in the product of the odd parts, leaving no copy of \(p\) for \(e\). In particular \(3^B\) is terminal. [Single-predecessor classification and product identity](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md)

Starting at \(3^B\), take successive odd parts of the previous value plus one. At each step a predecessor above 1 other than 3 is either the first missing value \(d\) or a smaller full prime power. The former option is discarded only if \(d\) is divisible by the base of a nonterminal component of the fixed path. The latter option requires a prime power with a previously unused base. The check retains extra possible prime powers by using necessary primality tests and exact integer roots. Distinct group labels can retain extra paths, while equal labels on genuine prime powers necessarily signify a common prime. For every tested \(B\) this process terminates at a compulsory obstruction before it can reach 1 or 3. The verifier checks that last condition explicitly. This explains the three small exponents left over. Their traces can reach 3 or 1 without first specifying \(d\).

## Exact search for each fixed path

For each possible pair \((B,d)\) freeze the entire path just traced, including its terminal \(3^B\). Form the remaining forest from roots \(1,3,d\), adding candidates \(q=2^j x-1\) below \(Q=2^h\), with the already used bases excluded. Each ordinary component may have at most one child and each base may be used at most once. A component sharing a prime with \(3d\) must be terminal. All root edges remain optional. For \(r\) candidate first edges below \(Q\), the discarded log abundance is at most \((2r+12)/(Q-1)\). Each such path loses at most \(2/(Q-1)\) past the cutoff, and wholly unseen paths contribute at most \(4/(Q-1)\) for each of the three roots. [Tail and rational log enclosures](missing-three-graph.md)

Write \(m_3,m_d\) for the numbers of first edges at the two missing roots. Comparing 3-adic valuations gives \(m_3+m_dv_3(d)\le B\), and both multiplicities are positive. When \(3\mid d\), enumerate each possible value of \(m_d\) and use the corresponding bound on \(m_3\). Otherwise keep simply \(m_3\le B\). Subtract first edges already present on the frozen path. The remaining dyadic cost is at most \(a+1\) less the frozen cost, with \(a=v_2(n)\), because \(\sum_q v_2(q+1)=a+1\) over the odd components.

The integer recursion enumerates skip and select choices for each eligible vertex, respecting both root caps, distinct bases, and the dyadic budget. It tests whether the summed directed log intervals can meet \(\log 2\) after allowing for the frozen path, the tail, and the seed \(\log(1+2^{-a})\). The large-\(a\) check for \(a\ge k\) allows a seed interval \([0,2^{-k}]\) and a budget at least the cost of the entire finite forest. Each smaller feasible \(a\) is tested with its own seed and budget. A row closes only when every multiplicity choice and binary exponent has been excluded. An independent subset enumeration checks the integer recursion on 500 small forests with varying integer intervals, budgets, and both root caps.

Build and run from this directory.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra missing_three_graph.cpp -o /tmp/check-two-registers
python3 check_register_forest.py /tmp/check-two-registers
python3 small_two_registers.py /tmp/check-two-registers
~~~

[Trace and graph generator](small_two_registers.py) · [Integer recursion](missing_three_graph.cpp) · [Independent finite subset check](check_register_forest.py)
