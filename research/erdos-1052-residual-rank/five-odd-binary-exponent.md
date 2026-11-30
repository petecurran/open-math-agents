# An odd binary exponent in the \(3^5\) alternative

Suppose \(n\) is unitary perfect, at most one missing predecessor differs from 3, and \(v_3(n)=5\). Write \(a=v_2(n)\). Then \(D(n)=\{3,d\}\) and

* \(a\) is odd and \(9\nmid a\).
* \(2048<d<2^{30}\). If \(3\mid a\) or \(3\mid d\), then \(d<2^{27}\).
* The exact components include \(5,7,11,13,19,23,31,61,243\), and at least one of \(37,43\). The ordinary edges include \(5\to19,\ 7\to13,\ 31\to61\to243\).
* If \(3\mid d\), then \(3\nmid a\), \(3\parallel d\), and the missing predecessors 3 and \(d\) occur exactly three times and once respectively.

If \(3\nmid d\), the missing predecessor 3 occurs exactly four times for \(3\nmid a\) and three times for \(3\mid a\). This eliminates the entire even-\(a\) branch, including unbounded \(a\). The odd-\(a\) branch and the unrestricted finiteness problem remain open. The earlier result gives the exact path from root 1 to \(31,61,243\), the bound \(d<2^{44}\), and terminality of \(243\). [Earlier alternative](five-or-large-prime.md)

## Small missing values and compulsory full components

For each odd \(5\le d<2048\), freeze the full \(31,61,243\) path and apply the previous three-root graph, with both missing-value birth caps and the dyadic budget. Skip values divisible by 31 or 61 since those full components are nonterminal, and omit the full value 243. All rows except \(d=83\) close. For 83, its full power is compulsory since \(83\mid d\). The terminal-path test below finds no possible trace ending at 1, 3 or 83. Thus \(d>2048\). [Forest rules and error bounds](small-two-register-exponents.md)

Now delete all paths born at \(d\). Their log abundance is at most \(2/(d-2)\). To force a full value \(q\), remove \(q\) and all its descendants from the graph on roots 1 and 3, bound that error by \(2/(2^g-2)\), and exhaust the graph. The five choices
\[
(q,g)=(5,4),(7,4),(11,6),(13,6),(19,7)
\]
all close with graph cutoff \(2^{29}\) and common binary-seed cutoff \(a\ge14\); smaller \(a\ge7\) are checked separately. The omitted \(d\)-paths cannot contain these values because their first component exceeds \(d\). Therefore 19 has full parent 5 and 13 has full parent 7. If \(v_2(a)=1\), then \(5\mid2^a+1\) and its full 5-component must be terminal. This contradicts the edge to 19.

## All remaining even exponents

For \(k=v_2(a)\ge2\), \(F_k=2^{2^k}+1\) divides \(2^a+1\), so every prime divisor of \(F_k\) requires a full terminal power. For \(2\le k\le13\), take respectively the known divisors
\[
17,\ 257,\ 65537,\ 641,\ 274177,\ 59649589127497217,\ 1238926361552897,\
2424833,\ 45592577,\ 319489,\ 114689,\ 2710954639361.
\]
The verifier checks primality by recursive Lucas certificates or trial division, and checks each Fermat divisibility directly. [Keller's Fermat factor table](https://homes.cerias.purdue.edu/~ssw/keller.html) · [Fermat factor search](https://www.fermatsearch.org/factors/faclist.php)

For \(k\ge14\) the general Fermat-divisor bound gives a prime \(p<2^{45}\) dividing \(F_k\) with \(p\equiv2\bmod3\), since \(B=5\) is odd and \(d<2^{44}\). Its order gives \(2^{k+2}\mid p-1\). Two independent finite enumerations cover every possible \(k,p\), including the empty range when \(2^{k+2}\ge2^{45}\). The first visits the arithmetic progressions at each \(k\), presieves and uses Montgomery multiplication. The second visits each possible modulus once for all \(k\), tests small trial factors, and squares using ordinary integer remainders. Both return exactly

| \(k\) | \(p\) |
|---:|---:|
| 18 | 13631489 |
| 19 | 70525124609 |
| 21 | 4485296422913 |
| 23 | 167772161 |
| 25 | 25991531462657 |
| 36 | 2748779069441 |

Each pair again has a compulsory terminal \(p\)-power. [General Fermat-divisor proof](fermat-missing-predecessors.md) · [First cover](fermat_seed_divisors.cpp) · [Independent cover](fermat_seed_crosscheck.cpp)

## Terminal powers

Each chosen prime \(p\) is non-Mersenne. If its exponent \(E\) has an odd prime factor, the first predecessor bounds \(p^E<(p+1)2^{44}\). Include every positive exponent in that small range, and \(E=1\). For a dyadic exponent \(E=2^j\), choose an odd prime \(\ell\) for which 2 is primitive and \(p^{2^{v_2(\ell-1)}}\not\equiv1\bmod\ell\). For \(j\ge v_2(\ell-1)\) the latter property persists. If \(s=v_2(p^2-1)+j-1>2(\ell-1)\), the first \(2(\ell-1)\) checkpoints are \(x_i=1+(p^E-1)/2^i\). As \(2^i\) runs through the nonzero residues twice, \(\ell\) divides two different checkpoints. As soon as \(p^E/2^{2(\ell-1)}>2^{44}\) they cannot both be full and neither can be missing. This bounds \(j\) effectively for each \(p\). The same method works if \(p=\ell\). [Non-Mersenne exponent theorem](uniform-component-exponents.md)

For moderate exponents enumerate the actual backward chain from \(p^E\), recording each permissible stop \(d<2^{44}\) before testing the full-component alternative. A full component has just one base, the three frozen components already belong to another complete path, and no prime of an internal full component may divide \(d\). Necessary primality tests and exact integer roots overestimate the possible continuations. For \(E\lfloor\log_2p\rfloor>300\), keep 256 bits for the shifts. At total shift \(i\) the checkpoint is \((p^E+c)/2^i\) for its accumulated offset \(c\). All tested checkpoints exceed \(2^{44}\); a repeated prime, two different prime divisors, or exact valuation one at a smaller prime obstructs the trace. The verifier explicitly requires a witness before running out of bits. For every compulsory Fermat prime every trace fixes \(d\) or is impossible. Each fixed \(d\) and full terminal suffix is then excluded by the three-root graph with both disjoint paths frozen. This exhausts \(k\ge2\). [Terminal trace enumeration](five_fermat_traces.py)

## Odd binary exponent

Write \(m_3,m_d\) for the numbers of births at 3 and \(d\). With \(a\) odd, the terminal identity gives
\[
5=1+v_3(a)+m_3+m_dv_3(d).
\]
In the two-root retained graph, limiting \(m_3\) to 2, 3 or 4 forces \(d<2^7,2^{27},2^{30}\), respectively. For each pair \((c,g)=(2,7),(3,27),(4,30)\), use height \(h=g+23\), seed cutoff \(k=g+4\), error \(2/(2^g-2)\), and the exact smaller seeds. Since \(d>2048\), we have \(m_3\ge3\). The displayed identity now gives the stated restrictions.

Under \(m_3\le4\), two further exclusions with \(g=11,h=50,k=40\) forbid the absence of 23 and the simultaneous absence of 37 and 43. Thus the three compulsory direct births at 3 are \(5,11,23\). When \(m_3=4\) there is exactly one more. The additional forced component extends either the edge \(19\to37\) or the edge \(11\to43\).

From this directory the complete replay builds the two Fermat covers and the integer graph checker, checks the covers on a small direct domain, and verifies every graph and terminal route.

~~~sh
python3 five_even_case.py
~~~

[Replay driver and exact graph parameters](five_even_case.py)
