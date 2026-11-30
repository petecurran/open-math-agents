# Two possible ordinary paths if one missing predecessor accounts for almost all the mass

Let \(n\) be a unitary perfect number beyond \(6,60,90,87{,}360\). Choose any distinct missing predecessor \(d\) and suppose the reciprocal sum of all the others satisfies
\[
 H_d=\sum_{e\in D\setminus\{d\}}1/e\ \le\ 2^{-207}.
\]
Then \(a=v_2(n)\) is even, 3 is an exact simple component, and the ordinary path starting at \(1\to3\) has one of the following two continuations.

| Required beginning | Consequence for \(d\) |
|---|---:|
| \(1\to3\to5\to z\) | \(d\le 2^{31}+4\) |
| \(1\to3\to11\to z\) | \(d\le 2^{24}+4\) |

In each case \(z\) exists and is an exact component of the form \(4^t y-1\), \(t\ge1\), for \(y=5\) or \(11\). Apart from \(y\) every component other than 3 is 1 modulo 3: the available factor of 3 has already been consumed at \(y\). This result bounds the reciprocal sum after deletion of **any** one missing predecessor throughout all other cases. The two stated continuations remain open.

## Restrict the first child

The earlier all-register estimate forces 3 to be full and nonterminal. Let \(y=3\cdot2^j-1\) be its child. This component is prime: if it were a nontrivial prime power, its exponent would have to be odd, and the odd quotient \((p^e+1)/(p+1)>3\) could not divide \(3\cdot2^j\). As the only factor of 3 has already been paid, \(a\) is even and every missing register is coprime to 3. Any nonterminal child of \(y\) must have even shift exponent, since an odd exponent would give a multiple of 3 greater than the full 3.

For \(a\ge23\) the earlier bound gives \(H_d+1/(y+1)>2^{-23}\), hence \(y+1<2^{24}\). For \(a\le22\) the dyadic budget gives \(j\le23\). Testing the possible prime births gives just \(5,11,23,47,191,383,6143,786431\). [Previous bound](other-register-mass.md)

## Bounds on the register

First retain just the ordinary paths from 1. Freeze \(3\to y\) and charge both factors. If \(y\) is allowed a child, give it a single optional successor using a virtual node of weight zero. All other retained vertices are 1 modulo 3. The logarithmic graph check at height \(k+15\) excludes total missing mass at most \(2^{-k}\) when \(a\ge k\), for the following choices.

| \(y\) | Continuation allowed? | \(k\) |
|---|---|---:|
| 5 or 11 | Terminal only | 10 |
| 23 | Either | 7 |
| 47, 191, 383, 6143, 786431 | Either | 6 |
| 5 | Either | 31 |
| 11 | Either | 24 |

For \(a<k\), the product over missing paths is a rational greater than one with denominator dividing \(2^a+1\), since ordinary paths telescope with numerator a power of two. Thus the total missing mass is at least \(1/[2(2^a+2)]\ge1/(2^k+4)\). In all cases \(1/d\ge1/(2^k+4)-2^{-207}>1/(2^k+5)\), so \(d\le2^k+4\).

## Exhaust the other child configurations

Test all odd \(d\ge5\) in each of the first three rows' bounded ranges, coprime to 3 and different from the full component \(y\). This gives 341, 341, 42, 21, 22, 22, 22 and 22 register choices for the eight child values, respectively. Keep all paths from 1 and \(d\) and allow the prescribed continuation at \(y\). Exclude duplicate prime bases; any base dividing \(d\) is terminal. If \(y\mid d\), it cannot have any successor.

The directed intervals enclose the fixed contribution of 3 and \(y\) and the same graph vertex factors as the earlier proofs. At cutoff \(Q\), if there are \(r\) candidate births from the three starting registers, the unexamined log contribution of those retained paths is at most \((2r+12)/(Q-1)\). This also covers later first successors of \(y\). If \(H_d\le2^{-k}\) the other paths cost at most \(2/(2^k-2)\) in log abundance. Each conclusive graph check uses \(k\le86\). An unresolved coarse interval is repeated with a finer graph or separated into multiplicities one, two and at least three for \(d\). In the last range, every included power with prime base \(p\mid d\) is at least \(p^3\). The finer checks all close when \(a\ge86\).

For \(a\le85\), there are at most 12 direct births from \(d\), since \(1+\cdots+13>86\). The removed product is greater than one, and, after retaining the 1 and \(d\) paths, its denominator divides \((2^a+1)d^j\) with \(j\le12\). Here \(d\le1028\), so \(2((2^{85}+1)1028^{12}+1)<2^{207}\). This contradicts the assumed bound for \(H_d\). Only nonterminal 5 or 11 can remain.

Compile the enumerator and run the finite certificate. It follows the lead's one-register graph method and uses the positive loss allowance from the several-register estimates. This is a computer-assisted written result. [Verifier](small_child_reduction.py) · [Integer forest enumerator](missing_three_graph.cpp) · [Lead's one-register classification](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 small_child_reduction.py /tmp/missing-three-graph
```
