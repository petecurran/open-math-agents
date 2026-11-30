# The first thirteen even-exponent cases with two missing predecessors

Let \(D=\{3,d\}\) be the two missing predecessors of a unitary perfect number, let \(a=v_2(n)\) be even, and put \(k=v_2(a)\). If \(k=1\) or \(2\), then **\(d=9\)**. If \(3\le k\le13\), there is **no solution** in this family.

For \(k=1\) this follows from the parity weight bound. For each \(2\le k\le13\), choose a certified prime divisor \(p\) of \(2^{2^k}+1\). It divides \(2^a+1\) because \(a/2^k\) is odd. Hence the exact power \(p^E\) in \(n\) is terminal. Each prime selected here is non-Mersenne. The cutoff \(d<2^{75}\) suffices throughout. [Parity bound](parity-birth-weight.md) · [Chosen primes and certificates](five_even_case.py)

If \(E\) has an odd prime factor, its first predecessor has mixed prime factors and \(p^E<(p+1)\max D\). Otherwise \(E=2^j\). For each base, an auxiliary prime \(\ell\) with primitive root 2 forces two ancestors divisible by \(\ell\) on the first \(2(\ell-1)\) single-shift steps at every sufficiently large \(j\). Both ancestors exceed the cutoff, which makes this repetition impossible. The verifier checks the auxiliary-prime condition and the length and numerical height of that initial run. For smaller \(j\) it uses the modular predecessor test or traces the actual integer until reaching a missing value, an ordinary root, or an impossible component. No extra fixed powers besides the terminal \(3^B\) are assumed in this calculation. [Exponent bound](uniform-component-exponents.md) · [Two collisions](five-odd-binary-exponent.md) · [Terminal trace enumeration](large_fermat_paths.py)

No ordinary root is reached. In increasing order of \(k=2,\ldots,13\) the respective numbers of possible terminal paths ending at missing values are 19, 9, 4, 9, 5, 1, 1, 3, 2, 4, 5 and 1. For each we freeze that path in the three-root abundance calculation, or discard its missing value by the previous factor tests. Two relatively large missing values, 102721 and 22796289, are excluded because their non-Mersenne prime factors admit no mutually compatible terminal paths. The unique exceptional path is the single component 17 with predecessor 9 at \(k=2\). The earlier pure-power result then gives \(17\nmid a\). [Factor restrictions](small-missing-census.md) · [Pure-power result](ternary-seed-obstruction.md) · [Full replay](fermat_branch_check.py)

~~~sh
g++ -O3 -std=c++17 missing_three_graph.cpp -o /tmp/fermat-branch-graph
python3 parity_birth_weight.py /tmp/fermat-branch-graph
python3 fermat_branch_check.py /tmp/fermat-branch-graph
~~~
