# Every remaining odd exponent at two missing powers of 3 has a prime factor above one million

Let \(n\) be unitary perfect, \(a=v_2(n)\) odd, and \(D(n)=\{3,3^h\}\) with \(h\ge2\). Then **some prime divisor of \(a\) exceeds \(10^6\)**. This excludes all odd exponents supported on primes through one million, at arbitrary multiplicities. The unrestricted problem and the possible larger-prime exponents in this family remain open.

Earlier exhaustive work leaves only \(h=2,3,5,7,9,13\). At every odd \(a\) in these families the only possible prime divisor of \(a\) congruent to 2 modulo 3 is 5, to the first power. The only seed prime of this residue class with odd valuation is 11. [Missing powers of 3](ternary-seed-obstruction.md) · [Order calculation and companion exclusions](odd-exponent-prime-divisors.md)

Assume the largest prime divisor \(r\) of \(a\) lies between 7 and \(10^6\). As in the general counting proof, \((2^r+1)/3\) supplies a prime \(q\equiv3\bmod8\) of odd valuation with \(\operatorname{ord}_q(2)=2r\). Since \(q>r\), it does not divide \(a\), so lifting keeps the valuation odd in the final seed. Its base divides no missing value because \(q>3\). If \(q\equiv11\bmod24\), the earlier endpoint theorem gives \(q=11\) and \(r=5\), contrary to the choice of \(r\). Thus \(q\equiv19\bmod24\). Its predecessor is 2 modulo 3 and is full since all missing values are powers of 3. The odd-exponent factorization at \(q\) gives \(v_q(n)=1\). The predecessor \(x=(q+1)/4\) is itself a simple prime. Indeed its base is 2 modulo 3 and non-Mersenne; a proper odd power at that base would have a mixed predecessor, whereas the predecessor of \(x\) is a missing power of 3. Consequently
\[
        q=2^s d-5,\qquad x=2^{s-2}d-1,\qquad
        d\in\{3,9,27,243,2187,19683,1594323\},\quad s\ge3 .
\]
This reasoning also works for small \(q\) because the full missing set is known. [Prime-order and rectangle arguments](odd-exponent-count.md)

The rectangle bound gives a finite ceiling for every shift. With \(R=10^6\), select nonnegative integers \(I,J\) with \((I+1)(J+1)>2R\). Put \(b=\lceil\log_2(\max(5,d)+1)\rceil\). Then \(q\le2^{I+bJ}\) and \(s\le1+I+bJ\). Two separate searches cover all the shifts to valid ceilings.

| \(d\) | Python shift ceiling | Surviving \((r,s)\) |
|---:|---:|---|
| 3 | 4896 | (7, 4) |
| 9 | 5653 | (47, 5) |
| 27 | 6320 | none |
| 243 | 7993 | none |
| 2187 | 9786 | none |
| 19683 | 10940 | none |
| 1594323 | 12941 | none |

The Python search removes shifts for which \(q\) or \(x\) has a proper small factor, then uses baby steps and giant steps to find all prime \(r\le R\) with \(2^r=-1\bmod q\). The C++ search uses a wider square rectangle and directly computes the common factors of \(q-1\) and the product of primes through \(R\). It tests \(2^r\bmod q\) at each candidate. Both allow unproven primes to survive and discard primality candidates only by a necessary test. The two retained triples give actual primes \(q=43,283\) respectively. Since \(47\equiv2\bmod3\), the earlier restriction excludes 47. [Python search and checks](odd_prime_power_sieve.py) · [Independent GMP search](odd_order_divisors.cpp)

It remains to eliminate exponents whose prime divisors all lie in \(\{3,5,7\}\). If \(27\mid a\), the prime 87211 has valuation one in \(2^{27}+1\). It cannot divide \(a\), so its terminal full component is 87211. Its predecessor 21803 must be full and has predecessor \(5451=3\cdot23\cdot79\), which is neither full nor a missing power of 3. If \(49\mid a\), the seed factor \(4363953127297\) of valuation one similarly forces its predecessor \(2181976563649=19^2\cdot73\cdot829\cdot99877\). This is again impossible. Since \(25\nmid a\), one has \(a\le 9\cdot5\cdot7=315\). The earlier sparse-family classification leaves only \(6,60,90,87360\) below \(a=3\cdot10^{32}\). The two with odd \(a\), namely 6 and 90, have respectively the empty missing set and the singleton \(\{3\}\). This also covers \(a=1\). [Exhaustion below the sparse-family threshold](five-exclusion.md)
