# Only exponent 5 or an odd prime above \(2^{60}\)

Let \(D\) be the missing odd predecessors in a unitary perfect number \(n\), and suppose \(|D\setminus\{3\}|\le1\). Besides \(6,60,90,87360\), every such \(n\) has \(D=\{3,d\}\). Write \(B=v_3(n)\). Then either

* \(B=5\), the ordinary path \(31\to61\to243\) occurs in full from root 1, and \(d<2^{44}\), or
* \(B\) is an odd prime greater than \(2^{60}\), and \(n\) has more than \(9\cdot10^{31}\) digits.

In particular every additional number in this class has **odd prime 3-adic valuation**. Existence in either remaining case is open. The argument builds on the small-exponent search and the two independent 60-bit checks. [Exponents 4 through 47](small-two-register-exponents.md) · [Large-exponent proof](sixty-bit-three-exponents.md)

## The three remaining traces

The prior result left \(B=2,3,5\) below the large threshold. Their complete backward traces to 3 or 1 are respectively \(9,5,3\), \(27,7,1\), and \(243,61,31,1\). At the first missing value greater than 3 the trace stops and fixes \(d\). For \(d=5,7,31\) at the corresponding stops, freeze the actual suffix and run the exact graph over roots \(1,3,d\) with the 3-adic and dyadic budgets. Each case closes. The following argument handles the other stop, \(d=61\). The merged base-case theorem lets every remaining graph start at \(a=v_2(n)\ge5\). [Lean base case, theorem small_two_exponent](https://github.com/lefttosolve2/open-math-agents/blob/fa0a5e51a5b9fb041fec85db874c41a59e555ab8/reductions/Erdos1052.erdos_1052.R2.lean)

If \(D=\{3,61\}\), a full power \(61^E\) occurs and \(E>1\) because 61 is missing. If \(E\) contains an odd prime divisor then the first predecessor already exceeds \((61^E)/(61+1)>61\) and is missing. For \(E=2^j\), the order of 2 modulo 61 is 60 and \(v_2(61^2-1)=3\), so \(j>58\) gives a missing value greater than \(61^E/2^{60}>61\). For each \(1\le j\le58\) the first four dyadic positions suffice. The verifier finds a position \(1\le i\le\min(4,j+1)\) and an odd prime \(\ell\le127\) dividing \(2^i+61^E-1\) exactly once. This is the numerator of the odd checkpoint \(1+(61^E-1)/2^i\), which exceeds 127. Thus a missing predecessor occurs by this position and exceeds 61. This rules out \(D=\{3,61\}\) at every \(B\). [Component exponent argument](uniform-component-exponents.md)

For the complete ordinary paths, remove the paths born at \(d\). Their total log abundance is at most \(2/(d-2)\) by telescoping and summing the available dyadic shifts. Test \(d\ge2^g\) by adding this error to the retained graph on roots 1 and 3. The frozen path consumes its usual cost, and an edge paid from 3 reduces the remaining cap \(m_3\le B\). The first row also permits the known solution 90 when \(a=1\), which is already covered by the Lean base case. The following graph cutoffs exclude all \(a\ge5\), using the common seed bound for \(a\ge k\) and exact seed intervals for \(5\le a<k\).

| \(B\) | Frozen full path | \(g\) | \(h=\log_2 Q\) | \(k\) |
|---:|---|---:|---:|---:|
| 2 | \(5,9\) | 7 | 27 | 13 |
| 3 | \(7,27\) | 6 | 26 | 12 |
| 5 | \(31,61,243\) | 44 | 64 | 50 |

For \(B=2,3\), test every remaining odd \(5\le d<2^g\) with the full three-root graph and both multiplicity caps. A value that is already full cannot be missing, and a nonterminal prime on the fixed path cannot divide \(d\). Every remaining graph closes. This exhausts those two exponents.

~~~sh
g++ -O3 -std=c++17 missing_three_graph.cpp -o /tmp/check-two-registers
python3 remaining_small_exponents.py /tmp/check-two-registers
~~~

[Exact graph rows and divisibility witnesses](remaining_small_exponents.py)
