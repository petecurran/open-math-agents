# A complete sparse case when 6 divides the exponent of 2

Among unitary perfect numbers \(n\) having at most one missing predecessor besides 3, the only one with positive \(a=v_2(n)\) divisible by six is **87,360**. Thus every other unitary perfect number in this exponent class needs at least two distinct missing values besides 3. This conclusion uses the [even-exponent classification](even-missing-nine.md), including its published trial-factoring inputs.

The earlier theorem reduces every additional even case to \(D=\{3,9\}\), \(a=2^k t\), \(t\) odd, \(k=1,2\), and \(B=v_3(n)>2^{60}\). Suppose \(3\mid t\).

For \(k=1\), the Gaussian norm argument excludes 13 from \(t\), since 13 is 5 modulo 8. The valuation of 13 in \(2^a+1\) equals one, by lifting from \(2^6+1=65\). It divides no missing value, so 13 itself is full and terminal. Its predecessor is 7 and the predecessor of 7 is 1. The existing terminal 5 has predecessor 3. Freeze the two complete paths. The exact three-root forest at height 110 excludes the branch even allowing every other birth and the full binary budget. [Gaussian layers](gaussian-seed-layers.md) · [Forest bounds](small-two-register-exponents.md)

At \(k=2\), \(241\mid2^{12}+1\) and \(a/12\) is odd, so 241 divides the binary seed. Its terminal exponent is dyadic: if an odd prime divided the exponent, its non-Mersenne base would give a mixed missing predecessor, whereas 3 and 9 are prime powers. In fact its exponent must be one.

To check this, set \(x=241^{2^j}\) and let \(j\ge1\). For \(1\le j\le5\), the actual preceding values above 9 encounter a mixed integer, certified by a pair of coprime divisors. For \(6\le j\le20\) the verifier gives a small prime occurring exactly once in a predecessor strictly greater than that prime. All the required initial single shifts exist because \(v_2(x-1)=j+4\). For \(j\ge21\), the first 24 single shifts are above 9. Since \(241^4\not\equiv1\bmod13\), \(x\not\equiv1\bmod13\) at every \(j\ge2\). The order of 2 modulo 13 is 12, so two of the 24 distinct full predecessors are divisible by 13. This is impossible.

The full terminal 241 now forces the ordinary path from 1 through \(31,61,121,241\). Freeze it together with the existing terminal 17 born from 9. The exact height-93 forest excludes the branch. Finally, the four previously classified numbers have binary exponents \(1,2,1,6\), respectively. The last, 87,360, has odd full components \(3,5,7,13\), with predecessors \(1,3,1,7\), so it meets the stated condition. [Exact certificate for both cases](check_nine_multiple_three.py)
