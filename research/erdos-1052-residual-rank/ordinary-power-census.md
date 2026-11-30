# Proper powers on ordinary paths, and a large exact component at a missing prime

Suppose 3 is a missing predecessor of a unitary perfect number. Consider the ordinary paths starting at 1 or 3 whose vertices are exact odd prime powers. Among their vertices below \(2^{1200}\) whose base differs from 3, the only possible proper powers are
\[
5^2,\quad11^2,\quad7^3,\quad139^2,\quad181^2 .
\]
This allows any other missing values, any exponents in the number, and any number of paths. The five candidate paths, with their roots, are

| Power | Path |
|---|---|
| 25 | 1, 7, 13, 25 |
| 121 | 1, 31, 61, 121 |
| 343 | 3, 11, 43, 343 |
| 19321 | 3, 5, 19, 151, 4831, 9661, 19321 |
| 32761 | 1, 8191, 16381, 32761 |

In particular, suppose \(D=\{3,p\}\) with \(p\) a non-Mersenne prime. Its exact component \(p^E\) has **dyadic exponent \(E\ge32\)** and **size \(p^E>2^{1200}\)**. Existence of such a number remains open.

## Two enumerations

Generate children \(q=2^j x-1\), \(j\ge1\), in increasing order from each current parent \(x\). The full power of 3 is terminal because 3 is missing. For targets with base other than 3, no multiple of 3 can occur on the path. A vertex congruent to 2 modulo 3 can therefore occur only as a birth from 3.

The first traversal tests whether a candidate is a proper power, extracts its maximal integer root when applicable, and retains any base which GMP has not certified composite. Bases may not repeat on a path. The second traversal uses a stack with no restriction on base reuse. It tests ordinary prime candidates by trial division and modular Fermat witnesses. For proper powers it tests squares by repeated exact square roots and independently precomputes odd-prime exponents at Mersenne bases. This suffices because if an exponent has an odd prime factor, its predecessor has mixed prime factors unless the exponent itself is prime and the base Mersenne. A mixed predecessor cannot occur on an ordinary path rooted at 1 or 3. A false positive in a primality screen can only enlarge the search. The two traversals visit 65,648 and 78,938 nodes. For the second traversal a final exact gcd check of every candidate's ancestors eliminates 49 and 625, whose paths already used 7 and 5 respectively. The two resulting lists agree. [First traversal](ordinary_repeated_components.cpp) · [Independent traversal](ordinary_power_crosscheck.cpp) · [List check](check_ordinary_power_lists.py) · [Exponent factorization](uniform-component-exponents.md) · [GMP arithmetic](https://gmplib.org/gmp-man-6.3.0.pdf)

## Returns to a missing prime

There is a general restriction on a shared prime power along *any* predecessor trace. Let the starting full component be \(p^E=xz\) and let \(d\) be a lower ancestor with \(x=p^v\mid d\), \(1\le v\le E\). After a total of \(s>0\) binary shifts, \(d=\lceil p^E/2^s\rceil\). Thus \(2^s d=xz+c\) with \(0<c<2^s\). Since \(x\mid c\) we get \(2^s>x\) and \(d\le z\). In particular \(E\ge2v\). If equality holds, then \(d=x\), and the square-return lemma gives \(2^s=x+1\). This forces \(v=1\) and \(p\) Mersenne, since an even power of an odd number is 1 modulo 8 while an odd power of exponent greater than one has a nontrivial odd factor in \((p^v+1)/(p+1)\). [Lean inequalities](SharedPowerReturn.lean) · [Square-return lemma](SquareRegisterReturn.lean)

Now take \(d=p<2^{75}\). Since \(p\) is missing but divides the number, \(E\ge2\). If \(p\) is non-Mersenne then \(E\) is a power of two. Its path starts at 1, 3 or \(p\). For a return to \(p\) and \(E\ge3\), \(p^{E-1}<2^s<p^E/(p-1)\). This forces
\[
p=\left\lfloor(2^s)^{1/(E-1)}\right\rfloor,
\qquad 1\le s\le75(E-1).
\]
Indeed \((p+1)^{E-1}(p-1)>p^E\) already at \(E=3\) and remains strict upon increasing \(E\). There is just one candidate per shift, obtained by exact integer root extraction. For \(E=2\) only Mersenne candidates are required. At each candidate the verifier checks the strict ceiling inequalities and all intervening predecessors. For \(E=2,4,8,16,32,64\) the only returns are respectively the square at \(p=7\) and the fourth power at \(p=5\). [Self-return verifier](prime_missing_returns.py)

Every candidate base in the ordinary table and in these two returns is below 8192. The small missing-value census rules out each as a non-Mersenne prime \(d\), and gives \(p>8191\) for this case. For \(E\le16\), the uniform \(p<2^{75}\) gives \(p^E<2^{1200}\), so the ordinary table and return tests cover every alternative. Thus \(E\ge32\). If \(p^E\) were below \(2^{1200}\), then \(p>8191\) forces \(E<128\), so the only additional dyadic exponents to check are 32 and 64. Neither has a return. Exact equality with \(2^{1200}\) is impossible by parity. [Small missing-value census](small-missing-census.md)

~~~sh
g++ -O3 -std=c++17 ordinary_repeated_components.cpp -lgmpxx -lgmp -o /tmp/ordinary-powers
g++ -O3 -std=c++17 ordinary_power_crosscheck.cpp -lgmpxx -lgmp -o /tmp/ordinary-crosscheck
/tmp/ordinary-powers 1200 > /tmp/ordinary-first.txt
/tmp/ordinary-crosscheck 1200 > /tmp/ordinary-second.txt
python3 check_ordinary_power_lists.py /tmp/ordinary-first.txt /tmp/ordinary-second.txt
python3 prime_missing_returns.py
~~~
