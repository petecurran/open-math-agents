# Removing an arbitrary missing predecessor

Let \(n\) be unitary perfect, apart from \(6,60,90,87{,}360\), and let \(D\) be its set of distinct missing odd predecessors. Choose any \(d\in D\) and put \(H_d=\sum_{e\in D\setminus\{d\}}1/e\). Each full component is an exact odd prime power dividing \(n\). Write \(a=v_2(n)\).

* If 3 is absent as a full component or has no child, then \(H_d>2^{-75}\) for **every** \(d\). This includes every odd \(a\).
* When 3 is absent as a full component and \(d\ne3\), the stronger bound \(H_d>2^{-15}\) holds.
* If 3 is a full component, set \(Y=0\) when it is terminal and \(Y=1/(y+1)\) when it has child \(y\). Then \(H_d+Y>2^{-65}\) for all \(a\), and **\(H_d+Y>2^{-23}\)** for \(a\ge23\).

Thus with two distinct missing values, both are below \(2^{75}\) whenever \(a\) is odd or 3 has no outgoing edge. For even \(a\) and nonterminal 3 the additive term records precisely which ordinary path is removed.

## Abundance after discarding paths

Each missing register \(e\) starts paths at distinct components \(2^j e-1\); the product of \(1+1/q\) over each whole path is at most \((1-2/(2^j e))^{-1}\). Remove all paths from missing registers other than \(d\). When 3 is full and has a child, also remove the path beginning at that child, retaining 3 itself. Let \(M\) be the product over the removed components. The removed paths are disjoint, and
\[
 1-1/M\le2(H_d+Y).
\]
Here \(Y=0\) for the no-full-3 case. In particular the removed log product is at most \(2/(2^k-2)\) if \(H_d+Y\le2^{-k}\). There is at least one other missing register by the published one-register classification, so \(M>1\). Each retained path starts at 1 or \(d\); their product telescopes to \(2^s d^j/T\), where \(T\) is the terminal product and \(j\) counts retained births from \(d\). Thus
\[
 2(H_d+Y)\ge1/((2^a+1)d^j+1),\qquad j(j+1)/2\le a+1.
\]
[Preceding path estimates](missing-three-graph.md) · [Single-register classification](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md)

## No full 3

For \(d=3\) use the all-exponent bound already proved. For \(d\ge9\) use the published lower bound \(\sum_{e\in D}1/e>1/8\) for a new number without a full 3. The fifth known example has a full 3. Subtracting \(1/d\le1/9\) proves the claim in this range. For \(d=5,7\) and \(a\ge6\), grow the forest from 1 and \(d\) to \(2^{12}\), omitting the unavailable 3 and \(d\). A component sharing a prime with \(d\) is terminal, since the missing shift already consumes that prime. The exact upper bounds close both cases for \(H_d\le2^{-6}\). For \(a\le5\) the denominator inequality above with \(j\le3\) gives \(H_d>2^{-15}\). [Bound beyond 3](all-three-mass.md) · [Prior total-mass bound without a full 3](https://github.com/Baseball6438/open-math-agents/blob/d9aca3ba0167a73103ae043d5226a07a97c4ff76/research/erdos1052/two-branches/DistinctParents.md)

## Full 3

After the deletion the component 3 is frozen. Apart from 3 no full power can be divisible by 3. A retained component congruent to 2 modulo 3 has a predecessor divisible by 3; this can only be the missing register \(d\) itself, with \(3\mid d\). Also \(9\nmid d\). For odd \(a\), the seed \(2^a+1\) has already paid the only factor of 3, hence the actual component 3 is terminal and \(Y=0\).

For odd \(5\le d\le87\) with \(9\nmid d\), the verifier enumerates the two-register forest with the factor \(4/3\) for frozen 3. All rows other than \(d=5\) close at graph height 20 with \(a\ge12\) and \(H_d+Y\le2^{-12}\). For \(d=5\) consider one birth, two births, and at least three births. The last alternative forces \(v_5(n)\ge3\), so 25 is unavailable. In the first two alternatives enumerate all permitted small birth subsets, keeping the full infinite-tail allowance. All close at height 34 with \(a\ge23\) and \(H_d+Y\le2^{-23}\). The total is 65 finite graph tests. They use the same directed logarithmic intervals and path tails as the preceding certificates.

For \(d\ge89\), the retained ordinary product is at most \(64/33\): frozen 3 contributes \(4/3\), the path from 7 contributes at most \(4/3\), and all remaining ordinary births use odd exponents at least five, whose total path losses are at most \(1/12\). If \(a\ge12\), then
\[
 \frac{64/33}{(1-2/89)(1-2\cdot2^{-23})}<\frac{2^{13}}{2^{12}+1}\le R(a).
\]
This rules out \(H_d+Y\le2^{-23}\).

For \(a\le11,d\ge8192\), delete the paths from \(d\) as well. The remaining ordinary product has numerator a power of two, so \(H_d+Y\ge1/[2(2^{11}+2)]-1/8192>2^{-65}\). The remaining small cases satisfy either \(a\le11,d<8192,j\le4\) or \(a\le22,d\le87,j\le6\). The denominator inequality gives \(H_d+Y>2^{-65}\) in both ranges.

Compile the integer enumerator as in the earlier proof, then run the complementary certificate. This is a computer-assisted written result. The even-exponent case with a small ordinary child of 3 still prevents a general lower bound for \(H_d\) without \(Y\). [Exact finite checks](other_register_mass.py)

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 other_register_mass.py /tmp/missing-three-graph
```
