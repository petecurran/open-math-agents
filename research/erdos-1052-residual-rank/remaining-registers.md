# Sharper dyadic budgets for the final register checks

The scans over the 43 and 157 profiles test each missing register with an exact large-\(a\) graph and a small-\(a\) rational denominator. A few registers need a sharper small-exponent estimate or a finer graph.

For fixed \(d\) and \(a<k\), take the greatest possible \(a<k\) respecting \(2\mid a\) or \(4\mid a\) as appropriate. Remove the cost of the known ordinary prefix. A birth from \(d\) at shift \(j\) must yield a possible prime power \(2^j d-1\) congruent to 1 modulo 3 and different from each fixed vertex. Its exponent costs \(j\) units. Enumerate the eligible shifts in increasing order and fit as many of the cheapest as the remaining budget permits. Every true selection has at most this many births, even if a relaxed primality test retains a composite. If this maximum is \(m\), the same denominator check \(2((2^a+1)d^m+1)<2^{207}\) covers all these small exponents.

Four full exclusions from the fine scan are reproduced below. The columns give graph height, loss exponent, greatest binary exponent in the complementary small range, and the certified birth-count bound.

| Prefix endpoint | Missing value | Height | Loss exponent | Greatest small \(a\) | Maximum births |
|---:|---:|---:|---:|---:|---:|
| 43 | 83 | 118 | 100 | 98 | 7 |
| 157 | 2506639 | 79 | 62 | 60 | 3 |
| 157 | 2514151 | 79 | 62 | 60 | 3 |
| 157 | 1993339 | 79 | 62 | 60 | 3 |

The exhaustive scans for the two entire profiles are still in progress. [Candidate sieve](small-missing-birth.md) · [Fine verifier](remaining_registers.py)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 remaining_registers.py /tmp/missing-three-graph 43 83
python3 remaining_registers.py /tmp/missing-three-graph 157 2506639
python3 remaining_registers.py /tmp/missing-three-graph 157 2514151
python3 remaining_registers.py /tmp/missing-three-graph 157 1993339
```
