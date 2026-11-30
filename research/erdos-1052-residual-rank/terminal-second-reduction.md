# The ordinary path through 5 must extend past its third prime

Suppose a unitary perfect number beyond 6, 60, 90 and 87360 has a missing predecessor \(d\) such that the sum \(H_d\) of the reciprocals of all other distinct missing predecessors is at most \(2^{-207}\). The preceding result allows three ordinary path prefixes. In both prefixes through 5, the next component must exist. More precisely, the component following \(z\) has the form \(2^j z-1\) with the following possibilities. The list permits false positives from the necessary prime-power test. [Three-prefix reduction](second-child-reduction.md)

| Prefix | Remaining possible exponents \(j\) |
|---|---|
| \(1\to3\to5\to19\) | 1, 3, 5, 21, 41, 49 |
| \(1\to3\to5\to79\) | 1, 3, 7, 15, 43, 57 |

## Excluding a terminal component

Freeze 3, 5 and \(z\), and first suppose \(z\) is terminal. The ordinary-only graph closes at loss exponent \(k_0=15\) for 19 and \(k_0=11\) for 79. Combining the graph for \(a=v_2(n)\ge k_0\) with the ordinary-product denominator for smaller \(a\) gives \(1/d+H_d\ge1/(2^{k_0}+4)\). Hence \(d\le2^{k_0}+4\). The exponents and the small-\(a\) denominator argument are as in the preceding reduction. Since 3 and 5 both have children, \(d\) is coprime to 15. It is odd and differs from the full component \(z\).

The exact two-register graph checks give the following counts. Each row tests only the values of \(d\) still present after the previous row. At the row where each \(d\) closes, the graph handles all \(a\ge k\). For \(a<k\) there are at most \(m=\lfloor(\sqrt{8k+1}-1)/2\rfloor\) direct births from \(d\). At least one other missing value exists by the lead's single-predecessor classification. The removed product exceeds one, and its denominator divides \((2^a+1)d^m\). Thus \(2H_d\ge1/((2^a+1)d^m+1)\). The verifier checks \(2((2^{k-1}+1)d^m+1)<2^{207}\) for every value at its first successful row. [Path and denominator derivation](other-register-mass.md)

| Graph height | Loss exponent \(k\) | Remaining for 19 | Remaining for 79 |
|---:|---:|---:|---:|
| Before enumeration | | 8737 | 545 |
| 19 | 12 | 7250 | 44 |
| 26 | 18 | 284 | 27 |
| 39 | 29 | 115 | 16 |
| 55 | 42 | 17 | 3 |
| 79 | 66 | 1 | 0 |
| 101 | 86 | 0 | 0 |

## Bounding the next component

Write \(K=86\) for 19 and \(K=66\) for 79. If \(a<K\), the dyadic budget is at most \(K\). The three fixed births already cost 5 for the prefix ending in 19 and 7 for the prefix ending in 79. If \(a\ge K\) and the next child \(w\) satisfies \(w+1\ge2^{K+1}\), cut its whole path, leaving \(z\) terminal in the retained forest. The effective sum governing the loss is now at most \(H_d+1/(w+1)\le 2^{-K}\). The ordinary-only check still bounds \(d\le2^{k_0}+4\), since \(1/(2^{k_0}+4)-2^{-207}-2^{-(K+1)}>1/(2^{k_0}+5)\). Every large-\(a\) terminal row above now applies to this cut graph, giving a contradiction.

In both cases a possible child \(w=2^jz-1\) has odd \(j\), since the exact 3 already pays for the shift of 5. The two dyadic bounds give \(j\le81\) and \(j\le59\), respectively. Testing all these odd exponents for possible prime powers gives the displayed lists. The third prefix \(1\to3\to11\to43\) and the general finiteness question remain open.

The proof uses exact integer software checks with directed rational bounds. Compile the graph enumerator and run the verifier from this directory. [Verifier](terminal_second_reduction.py)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 terminal_second_reduction.py /tmp/missing-three-graph
```
