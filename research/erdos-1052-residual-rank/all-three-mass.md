# A missing predecessor other than 3 has positive total reciprocal weight

For every unitary perfect number except \(6,60,90,87{,}360\), let \(D\) be the set of distinct missing odd predecessors. Then
\[
 \boxed{\sum_{d\in D,\ d\ne3}\frac1d>2^{-75}.}
\]
In particular, if \(D=\{3,d\}\) then \(d<2^{75}\), independently of both multiplicities and every exponent in the number. More generally there is such a value below \(2^{75}|D\setminus\{3\}|\). The fifth known number, whose missing predecessors are 5 and 55, is included.

For an odd prime \(p\mid n\), its full component is \(p^{v_p(n)}\). The odd part of one more than a component is its predecessor. A predecessor greater than one is missing if it is not itself a full component. Put \(a=v_2(n)\), \(B=v_3(n)\), and denote the displayed sum by \(H\).

If 3 is not missing, \(H\) is the entire distinct-predecessor reciprocal sum. The single-predecessor classification ensures that \(D\) is nonempty for the numbers in the theorem. The published absolute lower bound \(1/[4(2^{35}+1)]\) is stronger than required. We may therefore assume that 3 is missing. Then \(B\ge2\), and the full power \(3^B\) has no child, since a shifted component already consumes a factor of 3. [Absolute bound](https://github.com/Baseball6438/open-math-agents/blob/d9aca3ba0167a73103ae043d5226a07a97c4ff76/research/erdos1052/two-branches/DistinctParents.md) · [Single-predecessor classification](https://github.com/Baseball6438/open-math-agents/blob/59d00356e6f6fab9f630724ef5e953076f0e5493/research/erdos1052/two-branches/SingleParent.md)

## Large powers of 3

For \(B\ge48,\ a\ge75\) our earlier cutoff graph proves the displayed claim. For \(B\ge48\) and \(1\le a\le74\) there is the stronger bound **\(H>2^{-30}\)**. Retain just the paths with initial register 1 or 3. Some removed path exists by the classification. Thus the total dyadic weight of all retained edges is at most \(a\). A path of weight \(s\) starting at register \(r\) has every vertex strictly below \(r2^s\), by the child recurrence \(x\mapsto2^j x-1\). Consequently every retained component lies below \(3\cdot2^{74}<2^{76}\). The full 3-power exceeds this cutoff.

The earlier graph therefore has no unexamined retained tail at these 74 exponents. Use the exact individual targets \(\log 2-\log(1+2^{-a})\), allow a removed log product of \(2/(2^{30}-2)\), and debit the known edge cost \(v_2(q+1)\) whenever vertex \(q\) is selected. All 74 intervals are empty. [Original graph and product bound](missing-three-graph.md)

## Intermediate powers of 3

For \(2\le B\le47\), follow the predecessor chain of \(3^B\). If it encounters a smaller multiple of 3 exceeding 3, or an integer with exact valuation one at a proper prime divisor, an earlier or current value must be missing. Provided the trace has not reached 3 or 1, this gives a missing value other than 3 below \(3^B\le3^{47}<2^{75}\). Exact division with primes below 10,001 detects an obstruction for 43 of the 46 exponents. The three remaining chains are
\[
 3\to5\to9,\qquad 1\to7\to27,\qquad 1\to31\to61\to243.
\]

## The three short chains

For \(B=2,3,5\) respectively take \((h,k)=(18,10),(18,10),(65,50)\). Assume first \(a\ge k\) and \(H\le2^{-k}\). Every missing predecessor except 3 is at least \(2^k>3^B\). The appropriate entire chain is therefore present, ending at the terminal \(3^B\). Every internal vertex has its unique child fixed, and none of the bases on the chain can occur on another path.

Freeze this path, charging its exact product once. In the other retained paths no value is divisible by 3. Each value congruent to 2 modulo 3 is a prime birth from 3, by the preceding graph argument. There are at most \(B\) births from 3 because each consumes a 3; at \(B=2\) the fixed birth at 5 consumes one slot. Enumerate subsets of the possible remaining births below \(2^h\) of the largest allowed size; each smaller set is contained in such a subset. The upper bound for all continuations and later births uses the complete candidate list before restricting the subset. Each graph test encloses the fixed product, binary seed and removed product in the same way as the original graph. It excludes every one of the 6, 35 and 792 subsets, respectively.

If \(a<k\), write \(M>1\) for the removed product. As in the earlier small-exponent argument its denominator divides \((2^a+1)3^j\) with \(j\le B\). Thus \(2H\ge1-1/M\ge1/[(2^{k-1}+1)3^B+1]>2^{-74}\) in each case. This completes the bound for every \(a,B\).

## Exact replay

Compile the enumerator and run the complementary cases. The original three large-exponent rows use the commands in the linked preceding proof. Both ordinary and budget-constrained enumerator modes use the same interval arithmetic. This is a computer-assisted written theorem. The unrestricted finiteness of unitary perfect numbers is still open.

```sh
g++ -O3 -std=c++17 -o /tmp/missing-three-graph missing_three_graph.cpp
python3 all_three_mass.py /tmp/missing-three-graph
```

[Complementary case verifier](all_three_mass.py) · [Integer forest enumerator](missing_three_graph.cpp)
