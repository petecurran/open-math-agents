# Eight possible small missing values and two excluded prime divisors

Suppose a unitary perfect number has missing predecessors \(D=\{3,d\}\), with \(d\ne3\). A missing predecessor is the odd part of one more than an exact odd prime power, when that odd part exceeds one and is absent from the exact powers. Write \(m\) for the number of components having predecessor \(d\). Then

* If \(d<8192\), the complete list of necessary possibilities is \(9,27,31,243,381,1143,2187,3429\).
* At **every** size of \(d\), \(\gcd(d,35)=1\).
* If any of \(11,13,19,23\) divides \(d\), that prime is an exact terminal component, its exponent in \(d\) is one, and \(m=1\). If \(31\mid d\) then either \(d=31\), or 31 is an exact terminal component and again \(m=1\).

The list gives necessary conditions only. The earlier classification implies \(B=v_3(n)>2^{60}\), \(a=v_2(n)>3\cdot10^{32}\), and \(d<2^{75}\) throughout this branch. [Bounded-exponent theorem](five-exclusion.md) · [Missing-value bound](all-three-mass.md)

## Terminal prime factors

Every odd \(p\mid d\) divides \(n\), and its exact component \(p^E\) is terminal. An ordinary child would spend its whole valuation, although an occurrence of \(d\) already spends some. Cancellation along ordinary edges gives, for \(p\ne3\),
\[
E=v_p(2^a+1)+m\,v_p(d).
\]
For a non-Mersenne prime \(p\mid d\), \(E\) is dyadic. Otherwise the predecessor factorization gives a mixed missing value coprime to \(p\), incompatible with both 3 and \(d\). [Exponent factorization](uniform-component-exponents.md)

For each non-Mersenne prime below 8192 the calculation lists all possible ordinary terminal paths at \(p^{2^j}\). At high \(j\), the first consecutive single-shift predecessors are \(1+(p^{2^j}-1)/2^i\). Once their length exceeds the order of 2 modulo \(p\), one of these shares the original base above the missing ceiling, which is impossible. The optional smaller auxiliary-prime cutoff gives two repeated divisors instead. The numerical height is checked in both cutoffs. For intermediate exponents the modular trace demands a witness above the ceiling. Small exponents use the actual predecessors, recording a possible stop at a multiple of \(p\) before testing the ordinary alternative. A multiple of 3 cannot be internal because a missing 3 makes \(3^B\) terminal. A failed primality or prime-power condition can only stop the ordinary alternative. [Factor paths](missing_factor_paths.py) · [Auxiliary-prime argument](five-odd-binary-exponent.md)

Choose one compatible terminal path for each non-Mersenne factor. Their bases must be distinct and no internal base may divide \(d\). Each choice bounds \(m\le\lfloor E/v_p(d)\rfloor\). This leaves 643 possible \(d\) among the 4094 odd integers from 5 to 8191.

If \(p=2^s-1>3\) is a Mersenne prime, the order of 2 modulo \(p\) is the odd prime \(s\), so \(p\nmid2^a+1\). Its exact exponent is **exactly** \(m v_p(d)\), with the same \(m\) at all Mersenne factors. For each multiplicity at which any such power could fall below the chosen graph ceiling, trace the actual powers to \(1,3,d\), checking compatibility and freezing the resulting terminal paths. For the remaining multiplicities omit all powers of those primes up to the ceiling. When no such prime divides \(d\), only the ordinary terminal choices are required.

The three-root forest charges the seed less than \(2^{-200}\), encloses the unexamined path and birth tails, and checks the directed log intervals. Multiplicity already paid by frozen paths is debited before testing additional births. Each of the eight surviving values is unresolved only in the final multiplicity range of this computation. For a pure power of 3 this range has no new lower bound. [Mersenne terminal choices](mersenne_terminal_choices.py) · [Forest proof](small-two-register-exponents.md) · [Full census replay](small_missing_census.py)

## Why 5 and 7 cannot divide even a very large missing value

For \(p\mid d\), retain only ordinary paths rooted at 1 or 3 and let \(T\) be the sum of \(1/(q+1)\) over births from \(d\). Each such birth uses a distinct shift, so \(T\le 1/d\). If the simple prime \(p\) is absent, omit that vertex. If it is present, it is terminal, and all its ancestors are smaller than \(p\le d\), so its whole ordinary path can be frozen. All other powers of \(p\) are terminal whenever present. Exact height-18 forest calculations give the following lower bounds on \(T\).

| Prime | Simple prime absent | Simple prime full and terminal |
|---:|---:|---:|
| 5 | \(>1/16\) | \(>1/64\) |
| 7 | \(>1/16\) | \(>1/64\) |
| 11 or 13 | \(>1/64\) | |
| 19 | \(>1/128\) | |
| 23 | \(>1/8192\) | |
| 31 | \(>1/1024\) | |

Indeed, if \(T\le2^{-k}\) then the omitted product has log at most \(2/(2^k-2)\) by the actual-birth inequality. Even after allowing the seed, tail and this loss, the retained forest cannot reach its target in the indicated rows. In the code a dummy root larger than the cutoff enforces that every \(p\)-component is terminal and charges one extra harmless tail. [Loss inequality](actual-birth-weight.md) · [Exact tests](small_missing_census.py)

If 5 or 7 divides \(d\), the table forces \(d<64\); the census leaves no multiple of either. For the other rows absence forces \(d<8192\), where the only matching value is 31 itself. Whenever \(p\mid d\) is simple and terminal, its valuation identity immediately gives \(m=v_p(d)=1\).

The first two rows also hold without a bound on the number of missing values. If 3 is missing, \(a\ge200\), \(3^B>2^{18}\), and a missing value is divisible by 5 or 7, the total actual birth weight from missing roots other than 3 exceeds \(1/64\). If the corresponding simple prime is absent it exceeds \(1/16\). For these two primes their ordinary predecessors are 3 and 1 respectively, so their inclusion in the retained forest is automatic when they are full.

~~~sh
g++ -O3 -std=c++17 missing_three_graph.cpp -o /tmp/missing-census-graph
python3 small_missing_census.py /tmp/missing-census-graph
~~~
