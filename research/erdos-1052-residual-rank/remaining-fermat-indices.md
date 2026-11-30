# Five remaining higher Fermat indices in the two-missing-value case

Suppose exactly 3 and \(d\) are missing predecessors. Write \(a=v_2(n)\) and suppose \(k=v_2(a)\ge3\). Then
\[
k\in\{20,24,33,34,35\}.
\]
The cases \(k=1,2\) both require \(d=9\). Odd \(a\) is outside this argument. [First thirteen indices](fermat-branch-check.md)

The parity-independent graph bound gives \(d<2^{71}\). An odd-valuation prime divisor of \(F_k=2^{2^k}+1\) in residue 2 modulo 3 must exist and must be below \(2^{72}\). Its multiplicative order and the quadratic character of 2 make it 1 modulo \(2^{k+2}\). Thus \(k\ge70\) is impossible. A segmented sieve checks every candidate below \(2^{72}\) in these two residue classes for \(40\le k\le69\), preserving composites unless a trial divisor or modular power excludes them. Only two candidates satisfy the Fermat congruence, one each at indices 55 and 58. The independent Python sieve also checks indices 44 through 69. [Segmented sieve](wide_fermat_scan.cpp) · [Independent Python sieve](high_fermat_cover.py) · [Fermat divisor bound](ternary-seed-obstruction.md)

At indices 15–19, 21, 23, 25–32, 36–39, 42, 43, 55 and 58, test a specific divisor of \(F_k\) by the complete terminal-path argument used for the first thirteen indices. The selected primes are certified recursively from the factorization of \(p-1\). Every possible path from \(p^E\) closes by a previous bound on \(d\) or the exact three-root abundance test. For 14 and 22 the known large divisors are excluded outright by the seed congruences, even allowing arbitrary missing sets with the same upper bound. The two sieve survivors do not yield solutions. [Terminal enumeration](middle_fermat_probes.py) · [Large divisors at 14 and 22](seed-factor-residues.md)

The evidence establishes necessary conditions on \(k\). Finiteness in the five remaining cases and finiteness of all unitary perfect numbers remain open.
