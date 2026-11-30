# Three ordinary prefixes for concentration at a single missing predecessor

Let \(n\) be unitary perfect and different from \(6,60,90,87{,}360\). Suppose that for some missing predecessor \(d\), all the other distinct missing predecessors have reciprocal sum \(H_d\le2^{-207}\). Every such number must have one of these paths of **exact simple components**:

| Path | Bound on the chosen missing predecessor |
|---|---:|
| \(1\to3\to5\to19\) | \(d\le2^{31}+4\) |
| \(1\to3\to5\to79\) | \(d\le2^{24}+4\) |
| \(1\to3\to11\to43\) | \(d\le2^{24}+4\) |

The last component in each displayed path may have a successor. The exponent \(a=v_2(n)\) is even. In the first two rows \(4\mid a\), since a nonterminal exact 5 cannot divide the seed \(2^a+1\). With exactly two distinct missing values, any other value at least \(2^{207}\) forces one of the three rows. The three possibilities and the root finiteness problem remain open.

## Restricting the next child

The [first-child theorem](small-child-reduction.md) already forces a nonterminal \(y\in\{5,11\}\) after the component 3. Its successor is \(z=4^t y-1\) for \(t\ge1\). If \(a\le77\) then \(2t\le a+1\le78\). For \(a\ge78\), suppose \(z+1\ge2^{80}\). Delete the entire path beginning at \(z\), leaving \(y\) frozen. This increases the sum used in the bound on \(1-1/M\) from \(2H_d\) to at most \(2(H_d+1/(z+1))\), because the entire new path has product at most \((1-2/(z+1))^{-1}\). The new sum inside parentheses is below \(2^{-78}\).

The ordinary-only terminal-\(y\) graph at \(k=10\) then bounds \(d\le1028\): the total missing-register sum plus \(1/(z+1)\) must exceed \(2^{-10}\). The terminal-5 and terminal-11 graph rows for these \(d\) all close with \(k\le78\), as the earlier verifier's terminal schedule shows. Both arguments use only an upper bound on the deleted product, so they apply after the cut at \(z\). This rules out \(z+1\ge2^{80}\). Therefore in every case \(t\le39\).

## Testing the possible prefixes

Among these 39 exponents the relaxed prime-power test retains these values of \(t\):

| \(y\) | Retained exponents \(t\) |
|---|---|
| 5 | 1, 2, 4, 5, 6, 7, 9, 16, 24, 27, 36 |
| 11 | 1, 13, 25, 27 |

Freeze the exact components 3, \(y\), \(z\) in the ordinary path. Give \(z\) one optional child through a virtual node. If \(z\) shares a prime with \(d\), it has no child, because the missing predecessor already consumes that prime. The remaining graph and directed tail bounds are identical to those in the first-child proof. False-positive prime-power candidates are allowed; none of the negative conclusions depends on a probable-prime certification.

For all candidates except \((5,19),(5,79),(11,43)\), the ordinary-only graph closes at \(k=10\). This gives \(d\le1028\) including smaller \(a\), by the same numerator argument. The two-register graphs then exclude every eligible \(d\) by height 95 and loss exponent 78. For \(a\le77\) use the retained-path denominator bound with \(d\le1028\) and at most twelve distinct births. For the three surviving prefixes the ordinary-only exclusions have \(k=31,24,24\), respectively, giving the bounds in the theorem.

Run the finite certificate from the research directory. This is a computer-assisted written result. [Verifier](second_child_reduction.py) · [Shared graph generator](small_child_reduction.py)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 second_child_reduction.py /tmp/missing-three-graph
```
