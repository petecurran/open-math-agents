# The unique next component after 607

A unitary perfect number in the concentration regime \(H_d\le2^{-207}\) whose ordinary path starts \(3\to5\to19\to607\) must continue to the exact prime component **19423**. Combined with the earlier exclusions, the three remaining profiles start

\[
3\to5\to19\to607\to19423,\qquad
3\to5\to79\to157,\qquad
3\to11\to43 .
\]

This applies beyond the first four unitary perfect numbers and permits arbitrarily many missing predecessors. The actual-birth-weight version \(W_{\ne d}\le2^{-207}\) also suffices, because every exclusion uses the same upper bound on omitted reciprocal loss. [Concentration hypotheses](actual-birth-weight.md) · [Five possible shifts after 607](terminal-607.md)

Let \(w=607\,2^j-1\). The possible shifts were \(1,5,21,25,57\). With \(w\) included and permitted an optional child, the ordinary-only graph has loss exponent 12 for \(j=1\), 31 for \(j=5\), and 20 for the other three. The least-birth sieve supplies the possible registers. The exact terminal proof recorded the first successful loss exponent \(k(d)\) for each register; if \(2^{-207}+1/(w+1)\le2^{-k(d)}\), cutting the suffix at \(w\) excludes \(a\ge k(d)\). For smaller \(a\), retain the uncut path and check its rational denominator using the fixed dyadic cost \(10+j\). Other registers are tested on the entire fixed path through \(w\), with the same per-row check for small \(a\).

| Shift \(j\) | Possible registers | Remaining after virtual cut | Final required graph height |
|---:|---:|---:|---:|
| 1 | 228 | 228 | 108 |
| 21 | 35215 | 3310 | 96 |
| 25 | 35215 | 3310 | 96 |
| 57 | 35215 | 1 | 96 |

All four rows close. For \(j=5\), \(w=19423\) passes trial division through its square root. The theorem leaves this continuation open. The verifier rebuilds the terminal rows and rechecks all four eliminations. [Finite verifier](next_607.py)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 next_607.py /tmp/missing-three-graph
```
