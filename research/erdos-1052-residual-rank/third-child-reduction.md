# Three required ordinary paths under concentration at one missing predecessor

For a unitary perfect number beyond 6, 60, 90 and 87360, suppose the sum of reciprocals of all distinct missing predecessors other than some chosen \(d\) is at most \(2^{-207}\). The ordinary forest must include one of the following paths of exact prime components.

| Required path | Bound on \(d\) |
|---|---|
| \(1\to3\to5\to19\to607\) | \(d\le2^{31}+4\) |
| \(1\to3\to5\to79\to157\) | \(d\le2^{24}+4\) |
| \(1\to3\to11\to43\) | \(d\le2^{24}+4\) |

The preceding theorem reduced each of the first two rows to six candidate shifts for the fourth component. For each shift \(j\), set \(w=2^jz-1\), where \(z=19\) or 79. Freeze the full prefix through \(w\) with one optional child for that endpoint. Each candidate \(d\) is coprime to \(15z\), since 3, 5 and \(z\) have children and already spend their entire valuations there. Also \(d\ne w\) since \(w\) is full. [Previous theorem and shift lists](terminal-second-reduction.md)

The ordinary-only graph gives the following loss exponents for the six shifts in their previous order. These give \(d\le2^k+4\) for each candidate by the ordinary-product denominator argument.

| \(z\) | Candidate shifts | Ordinary-only loss exponents \(k\) |
|---|---|---|
| 19 | 1, 3, 5, 21, 41, 49 | 10, 8, 31, 15, 15, 15 |
| 79 | 1, 3, 7, 15, 43, 57 | 24, 13, 11, 11, 11, 11 |

In ten of the twelve cases the two-register graph and small-\(a\) denominator together exclude all possible \(d\) in these bounded ranges. At each successful graph row with loss exponent \(k\), the verifier confirms \(2((2^{k-1}+1)d^m+1)<2^{207}\) with \(m=\lfloor(\sqrt{8k+1}-1)/2\rfloor\). This covers \(a<k\); the graph covers \(a\ge k\). All ten cases close by height 101. The two survivors are \(19\cdot2^5-1=607\) and \(79\cdot2-1=157\), both prime. The profile through 43 has the third bound from the earlier theorem. The three full paths and Erdős #1052 remain open. [Graph generator](small_child_reduction.py) · [Finite verifier](third_child_reduction.py)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 third_child_reduction.py /tmp/missing-three-graph
```
