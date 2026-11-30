# The path through 607 has a further component

Under the concentrated missing-predecessor hypothesis of the three-prefix theorem, the path \(3\to5\to19\to607\) continues to a full component \(607\,2^j-1\), where

\[
j\in\{1,5,21,25,57\}.
\]

The three-prefix theorem assumes a unitary perfect number beyond 6, 60, 90 and 87360, and \(H_d=\sum_{e\ne d}1/e\le2^{-207}\) for some missing predecessor \(d\). Here \(e\) runs over distinct missing odd predecessors. [Three-prefix theorem](third-child-reduction.md)

With 607 treated as terminal, the ordinary-only graph has loss exponent 20 at height 35. The smallest birth from \(d\) is consequently below 1398109 by the same-parity geometric bound. We enumerated all prime powers to that bound twice, first with a global sieve and then from prime bases in independently sieved segments. Filtering the admissible births gives 37945 records and 35274 distinct candidate values of \(d\), with maximum 699019. The two lists agree element by element. [Small-birth bound](small-missing-birth.md)

| Graph height | Loss exponent | Input candidates | Candidates remaining |
|---:|---:|---:|---:|
| 41 | 30 | 35274 | 3314 |
| 52 | 39 | 3314 | 453 |
| 65 | 50 | 453 | 16 |
| 79 | 62 | 16 | 1 |
| 96 | 77 | 1 | 0 |

The retained paths start at 1 or \(d\). For \(a=v_2(n)\ge k\) each successful graph excludes the allowed product with the 607 endpoint frozen. For \(a<k\), the four fixed births cost ten dyadic units and \(4\mid a\). If \(j_0\) is a lower bound for the first possible shift at \(d\), then \(m\) such births consume at least \(m(j_0+m-1)\) units, by parity. At the row where \(d\) closes, the verifier checks \(2((2^a+1)d^m+1)<2^{207}\) using the greatest possible \(a<k\) and the corresponding upper bound on \(m\). The positive omitted product has denominator dividing \((2^a+1)d^m\), yielding the contradiction in this range. [Small-exponent test](missing_birth_deeper.py)

Now suppose a child \(w\) of 607 has \(w+1\ge2^{78}\) and \(a\ge77\). Delete the suffix starting at \(w\); its reciprocal loss is at most \(2/(w+1)\). The effective omitted weight is at most \(2^{-207}+2^{-78}<2^{-77}\). The high-\(a\) ordinary-only graph still forces the same bound on the least birth from \(d\), because \(2^{-20}-2^{-207}-2^{-78}>1/(2^{20}+5)\). The birth from \(d\) lies on a different path from the deleted ordinary suffix. Every applicable two-register large-\(a\) row therefore still excludes the cut forest. Hence \(w+1<2^{78}\) when \(a\ge77\). For \(a<77\) the four previous edges cost ten units, giving \(j\le67\). All candidate shifts are odd by the exact 3 component. Restricting to the remaining possible prime powers gives the five indices above. [Suffix bound](terminal-second-reduction.md) · [Verifier](terminal_607.py)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 terminal_607.py /tmp/missing-three-graph
```
