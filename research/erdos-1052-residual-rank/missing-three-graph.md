# A positive reciprocal sum beyond the missing predecessor 3

Let \(D\) be the distinct odd predecessors missing from the exact odd components of a unitary perfect number \(n\). The predecessor of \(q=p^{v_p(n)}\) is the odd part of \(q+1\), and the value 1 is excluded from \(D\). Put
\[
 B=v_3(n),\quad a=v_2(n),\quad H=\sum_{d\in D,\ d\ne3}\frac1d.
\]

**Whenever \(B\ge48\), we have \(H>2^{-93}\), for every binary exponent \(a\).** Thus at least one missing predecessor differs from 3. If there is exactly one such value, it is less than \(2^{93}\), with no bound on the number of components that share it. More generally the smallest such value is below \(2^{93}|D\setminus\{3\}|\).

The following stronger bounds apply for larger binary exponents. The enumerator and arithmetic enclosures are implemented independently here. The two-register forest search follows @Baseball6438's proof for a single distinct missing predecessor. The present result allows any number of other missing predecessors and controls their combined reciprocal sum. [Preceding classification and graph method](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md)

| Minimum \(B\) | Minimum \(a\) | Conclusion | Graph cutoff | Vertices |
|---:|---:|---|---:|---:|
| 48 | 75 | \(H>2^{-75}\) | \(2^{76}\) | 1,397 |
| 49 | 73 | \(H>2^{-73}\) | \(2^{77}\) | 1,434 |
| 50 | 72 | \(H>2^{-72}\) | \(2^{78}\) | 1,458 |

## Proof of the graph bounds

Retain the paths starting at 1 or 3, and write \(M\) for the product of \(1+1/q\) over all removed components. Every missing predecessor \(d\) has at most one birth at each dyadic exponent. The full path starting at \(2^j d-1\) contributes at most \((1-2/(2^j d))^{-1}\), by telescoping the smallest possible successors. Multiplying the reciprocal bounds gives \(1-1/M\le2H\). In particular, under a candidate bound \(H\le2^{-k}\),
\[
 \log M\le -\log(1-2H)\le 2/(2^k-2).
\]

For the cutoff \(Q\) in each row, \(3^B>Q\). A retained component below \(Q\) cannot be divisible by 3. A retained component congruent to 2 modulo 3 must be a direct birth from 3, because its predecessor is smaller and divisible by 3. This birth is prime. Indeed, if it were an odd power \(p^e\) with \(e>1\), the odd factor \((p^e+1)/(p+1)>3\) would divide \(3\cdot2^j\), which is impossible. Even powers cannot be 2 modulo 3.

Generate all possible retained components below \(Q\) by the recurrence \(y=2^jx-1\) from the two initial registers. Failed Fermat tests rule out primes, and exact integer roots recognize possible prime powers. Allowing composite false positives only enlarges the search. The geometric group and parent rules are enforced: two powers of the same prime cannot both be exact components, and an exact component can have at most one child. Each birth from 1 or 3 is independently optional.

The intervals for \(2^{112}\log(1+1/q)\) are directed integer enclosures from the alternating series. The target \(2^{112}\log 2\) is enclosed using the positive series for twice the inverse hyperbolic tangent of \(1/3\). An included subtree costs its vertex plus at most the largest child subtree. During the exhaustive skip-or-select recursion each eligible sibling group keeps this maximum. The upper bound may count incompatible groups separately. It never drops an available continuation.

There are 21, 21 and 22 eligible births below the respective cutoffs. If there are \(r\) such birth candidates, at most \(r\) paths can continue beyond the cutoff, each contributing at most \(2/(Q-1)\) in log abundance. Unseen births for each of the two registers contribute in total at most \(4/(Q-1)\) per register, by doubling the first value plus one. Thus all unexamined retained components together cost at most \((2r+8)/(Q-1)\). For \(a\ge k\), the binary seed costs at most \(2^{-k}\) in log abundance. The resulting required interval for the retained graph has lower endpoint
\[
 \log2-2^{-k}-2/(2^k-2)-(2r+8)/(Q-1)
\]
and upper endpoint \(\log 2\). All three searches exhaust the interval with 19,492,527 recursive calls each.

## Smaller binary exponents

Assume \(B\ge48\) and \(a\le74\). The published classification for at most one distinct missing predecessor gives \(D\setminus\{3\}\ne\varnothing\), since none of its four examples has \(B\ge48\). Therefore \(M>1\). Write \(s\) for the total dyadic weight of the retained paths, \(j\) for the number of retained births from 3, and \(T\) for the product of their terminal components, including the terminals of retained paths from 1. Telescoping each path shows that the retained product equals \(2^s3^j/T\). Hence
\[
 M=\frac{2^{a+1-s} T}{(2^a+1)3^j}.
\]
Here \(s\le a+1\), and distinct first exponents give \(j(j+1)/2\le a+1\le75\), so \(j\le11\). The numerator is an integer greater than the denominator. It follows that
\[
 2H\ge1-1/M\ge\frac1{(2^{74}+1)3^{11}+1}>2^{-92}.
\]
Combining this with the first graph row proves the stated uniform bound.

## Replay

Compile the C++ source and run each exact Python row from the same directory.

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 missing_three_graph.py /tmp/missing-three-graph 76 75
python3 missing_three_graph.py /tmp/missing-three-graph 77 73
python3 missing_three_graph.py /tmp/missing-three-graph 78 72
```

These are computer-assisted written results. The full finiteness problem remains open. [Graph generator and directed bounds](missing_three_graph.py) · [Integer enumerator](missing_three_graph.cpp)
