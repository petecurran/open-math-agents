# The first four numbers exhaust the two-predecessor class below the large-prime threshold

Let \(D(n)\) consist of the odd parts greater than 1 of \(q+1\) that are absent from the exact odd prime powers of a unitary perfect number \(n\), as \(q\) ranges over those prime powers. Suppose \(|D(n)\setminus\{3\}|\le1\). Then \(n\) is one of
\[
6,\quad60,\quad90,\quad87360
\]
or \(v_3(n)\) is an odd prime greater than \(2^{60}\), \(v_2(n)>3\cdot10^{32}\), and \(n\) has more than \(9\cdot10^{31}\) decimal digits. In particular the four displayed numbers are the complete list in this class below \(10^{9\cdot10^{31}}\).

The previous results left exactly \(v_3(n)=5\) below the large-prime threshold. The proof here excludes that exponent at every binary exponent. The large-prime case and the full Erdős finiteness problem remain open. [Previous dichotomy](five-or-large-prime.md) · [Digit bound](sixty-bit-three-exponents.md)

## The possible prime divisors of the missing value

Assume \(B=v_3(n)=5\). The parity proof gives \(D(n)=\{3,d\}\), \(2048<d<L=2^{30}\), \(a=v_2(n)\) odd, and the compulsory components \(5,7,11,13,19,23,31,61,243\). At least one of 37 and 43 occurs. The ordinary edges \(5\to19,\ 7\to13,\ 31\to61\to243\) show \(5,7,31,61\nmid d\), where each exclusion is individual. When \(3\mid d\) its exponent in \(d\) is one, there is exactly one birth at \(d\), and \(d<2^{27}\). [Parity proof and graph parameters](five-odd-binary-exponent.md)

Fix an odd prime \(p\ne3\) dividing \(d\), and put \(E=v_p(n)\). The missing value has consumed some of the \(p\)-valuation, so \(p^E\) is a terminal full component. If \(p\) is non-Mersenne and \(E\) has an odd prime divisor, the odd part of \(p^E+1\) has at least two distinct prime divisors. This makes it a missing predecessor, although it differs from both 3 and \(d\), the latter by coprimality with \(p\). Hence **at any non-Mersenne prime dividing \(d\), the exponent is a power of two** (including 1). [Factorization](uniform-component-exponents.md)

For \(E=1\), all ancestors of \(p\) are smaller than \(p\le d\), so the path is rooted at 1 or 3. For \(E=2\) a shared-prime obstruction gives the same conclusion at non-Mersenne \(p\). If an ancestor after \(s>0\) binary shifts equals \(d\), it is \(\lceil p^2/2^s\rceil\). Set \(c=2^sd-p^2\), so \(0<c<2^s\) and \(p\mid c\). Hence \(p<2^s\). Also \(d\ge p\) implies \(2^s(p-1)<p^2\), which gives \(2^s\le p+1\). This forces the Mersenne exception \(p=2^s-1\).

Consequently the powers \(p,p^2\) at non-Mersenne divisors of \(d\) occur on ordinary paths from 1 or 3 below \(L^2\). Generate these paths, allowing necessary primality tests and exact integer roots, imposing the mandatory children of 5 and 7, and excluding bases already on the \(31,61,243\) path. Record prime endpoints less than \(L\) and square endpoints with prime base less than \(L\). A separate traversal factors the proposed components in batches, verifies their products, and demands two coprime nontrivial divisors before rejecting a candidate with mixed factors. It obtains the same 119 possible base lists, including allowed Mersenne entries. The only square endpoints are \(139^2=19321\) and \(181^2=32761\). [Ordinary paths](five_register_factors.py) · [Independent traversal](five_factor_replay.py)

## Excluding all higher dyadic powers

For non-Mersenne \(p\le32768\), test the higher dyadic exponents using the earlier uniform auxiliary-prime cutoff. Actual small integers give the complete backward path and every possible stop. A stop at \(d\) must be a multiple of \(p\) in the stated interval, and an ordinary trace can stop at 1 or 3. Modular traces for large powers require an explicit obstruction above \(2^{44}\). There are no possible returns of either kind for \(E=2^j,\ j\ge2\). [Small-base test](five_register_factors.py) · [Certified cutoff and traces](five_fermat_traces.py)

For \(32768<p<2^{30}\), two independent C++ programs cover all **54,396,514** non-Mersenne prime bases. Every tested odd checkpoint above \(L\) must be full. It cannot be divisible by a smaller compulsory full prime, cannot be divisible exactly once by a smaller prime, and cannot share a prime with another such checkpoint.

* The first implementation chooses an explicit upper cutoff on \(j\) for each \(p\). For the dyadic initial checkpoints \(x_i=1+(p^{2^j}-1)/2^i\), a primitive-root auxiliary prime forces either one collision with a compulsory base or two with each other. Both checkpoint length and numerical height are checked. For the finite \(j\), the low residue of \(p\) determines a block of the bits of \(p^{2^j}\). The program first filters the block against seven compulsory bases, then directly tests the relevant odd checkpoints by their cumulative additive offsets modulo prime squares. It leaves zero unresolved pairs. [First large-base sieve](five_large_factor_sieve.cpp)
* The other implementation uses one ordinary Eratosthenes sieve and begins with the first \(j+1\) successive odd halvings, which exist because \(v_2(p^{2^j}-1)\ge j+2\). It filters the range \(2\le j<256\) against small-prime residues. Beyond 255 it checks entire repeated-squaring cycles, requiring a collision for every future residue at at least one modulus. For remaining small exponents it recovers the actual successive shift lengths and repeatedly divides each odd-prime-square residue using modular inverses. It independently accounts for the same number of primes and also leaves zero pairs. [Independent large-base sieve](five_large_factor_crosscheck.cpp)

For clarity on numerical height, in the first program all prefix-table positions are at most 29; already \(p^4>2^{60}\). The longer tests on \(2^j\)-powers limit their positions to \(2^j\lfloor\log_2 p\rfloor-31\) or use a fixed length below 61 once \(j\ge4\). In the second program the initial \(j+1\) positions satisfy \(p^{2^j}/2^{j+1}>L\) already for \(j=2\) and increasingly thereafter. The bound remains valid for the at most 212 positions used in its tail cycles. Thus the programs only require fullness where it follows from \(d<L\).

## Exhausting the missing values

The only odd Mersenne primes below \(L\) still available as factors of \(d\), aside from 3, are \(127,8191,131071,524287\). Allow them with unrestricted exponents up to the size bound. For a non-Mersenne factor choose one of the ordinary terminal paths above. If \(p^v\parallel d\), and \(m_d\) is its birth multiplicity, the valuation identity gives \(vm_d\le E\). Chosen terminal paths for distinct factors must have distinct bases throughout because each component has at most one child. A missing value cannot be on a chosen full path or contain a prime belonging to an internal component of that path.

Multiply the available primes to generate every \(d\) in range. Two independent multiplicative enumerations agree before path compatibility is imposed. Exclude \(11\cdot19\mid d\), since 11 and 19 would both be terminal despite the compulsory disjunction of \(11\to43\) and \(19\to37\). At most one root-3 birth other than \(5,11,23\) is available, and none when \(3\mid d\). These necessary rules leave **10,004 distinct missing values and 10,004 terminal path choices**. The counts with zero through six fixed additional paths are \(19,392,2768,4482,2156,186,1\).

For every choice freeze the complete \(31,61,243\) path and each required terminal path. Use the graph on roots \(1,3,d\) with the original rational tail bounds. The seed pays at least one factor of 3 because \(a\) is odd, so the available contributions at the missing roots satisfy \(m_3+m_dv_3(d)\le4\). Impose each recorded upper bound on \(m_d\) and the full binary cost. Every large-\(a\) interval and every smaller feasible individual \(a\) closes. The proof allows further optional ordinary paths and Mersenne components at this final step. [Terminal cases and graph checks](five_candidate_registers.py)

The complete replay requires Python, a C++20 compiler and GNU coreutils for factor hints.

~~~sh
python3 five_factor_replay.py
~~~
