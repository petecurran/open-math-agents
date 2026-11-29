# Nine possible bases when exactly one odd prime is repeated

Let \(n\) be unitary perfect. If exactly one odd prime \(p\) divides \(n\) to exponent at least two, then

\[
p\in\{3,5,11,17,19,23,41,53,257\}.
\]

This restricts the base for every binary exponent, every exponent of the repeated prime, and every number of simple prime factors. The known examples with a repeated odd prime use 3 or 5. The other seven values are possibilities left by the proof. [Exact replay](unique_repeat.py)

Write \(a=v_2(n)\), \(e=v_p(n)\), and \(B=2^a+1\). The unitary identity is the product of \(x+1\) over the exact prime-power components \(x\), equal to \(2n\). In particular, any ordinary odd prime dividing a component increment is supplied exactly once and occurs simply in \(n\). All solutions are even, since with odd \(n\) the 2-adic valuation of the product would force at most one prime-power component, which cannot itself give a solution.

Earlier fixed-core work proves that a solitary repeated base above 65,537 would have to divide a particular Fermat number and have even exponent. The nine-base conclusion also excludes these possibilities, as well as 7 and 13. [Earlier fixed-core bounds, section 4](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt)

## An interval bound uniform in the repeated exponent

Suppose \(p>3\). If 3 divides \(n\), at most one increment can supply it. If that increment belongs to an ordinary prime \(s\), then \(s=2\bmod 3\), and all other ordinary primes besides 3 are 1 modulo 3. Remove 3, \(s\), and the ordinary descendants forced by \(s+1\). Repeated demands on any ordinary prime give a contradiction. Keep these removed components in the abundance product exactly. The prime \(s\) itself can be demanded by one remaining increment, unless it is already supplied by the binary seed. If 3 is absent, or is supplied by the binary or repeated component, no ordinary prime is 2 modulo 3. Remove 3 if present.

The remaining simple forest has the same interval bounds as the [fixed-core forest](fixed-cores.md). Its possible vertices now have the form

\[
x=2^u p^j w\prod_{t\text{ child}} t-1,\qquad u\ge1,\quad j\ge0.
\]

Here \(w\) is 1 or the unpaid supplier \(s\). The whole forest may spend \(s\) at most once. No bound on the total number of copies of \(p\) is needed. A forest truncated at \(K\) sees only finitely many of these labels. Every ordinary vertex passes a primality test and the condition \(x=1\bmod3\). The exact lower abundance omits the repeated and binary components. The upper abundance includes \((1+p^{-e_{\min}})(1+2^{-a_{\min}})\).

Each unseen leaf of value \(2^u d-1\) contributes a denominator loss at most \(2/(2^u d)\) to its whole ascending path. For a given \(w\), enumerate \(d=w p^j\) through \((K+1)^2\). At each such label test the first 24 unseen dyadic candidates using necessary Fermat and residue tests, then bound the rest geometrically. Starting at the first unexamined label \(D\), the total remaining loss over its powers of \(p\) and all \(u\ge1\) is at most \(2p/((p-1)D)\). The existing-root parent bound tries the same labels up to the first possible unseen-child boundary. Enlarging the label budget independently on different paths preserves the upper bound. Focused enumeration retains every extension of each surviving forest. An independent traversal that factors every small vertex directly reproduces the complete tree profiles through 2,000 for four pairs of base and supplier budget. The largest successful cutoff was \(9\,223\,372\,036\,854\,775\,808\,000\), within the twelve-base deterministic primality range. [Forest implementation](variable_core.py) [Primality range](https://doi.org/10.1090/mcom/3134)

## Excluding every base at least 1,000

The [shared-prime bound](shared-prime-bound.md) gives \(p<10^{11}\), since only \(p\) can be shared, and all three exceptions have squarefree odd part. At \(a<10\), every prime reached from \(B\le513\) is below 1,000. Trace all simple children. A square or a repeated encounter is impossible. Otherwise all the odd factors cancel in the abundance of the binary component and the reached vertices, giving a power of two strictly greater than one. The additional component \(p^e\) would raise the total above two.

At \(a\ge10\), the [small shared-mass argument](suppliers.md) applies since the shared sum is at most \(1/1000\). It gives even \(a\), an ordinary supplier \(s=5\) or 11 absent from \(B\), and even exponent in \(n\) for every prime divisor of \(B\) equal to 2 modulo 3. Put \(k=v_2(a)\). The Fermat number \(F_k=2^{2^k}+1\) divides \(B\) and is 2 modulo 3. Hence its prime divisors that are 2 modulo 3 must all equal \(p\).

For \(k\ge2\), a prime divisor \(q\) of \(F_k\) has \(\operatorname{ord}_q(2)=2^{k+1}\). This gives \(q=1\bmod8\). The quadratic character of 2 is therefore 1 modulo \(q\), giving \(q=1\bmod 2^{k+2}\). For \(k\ge35\) this exceeds the bound on \(p\). For \(k\le5\) use the explicit Fermat numbers and \(F_5=641\cdot6700417\). From \(k=6\) through 34, enumerate every integer below \(10^{11}\) satisfying the two residue conditions and the lower bound 1,000. Discard multiples of 5, 7, 11 and 13. Test the defining divisibility by repeated squaring. The replay checks the complete output and proves every surviving candidate prime. This calculation also agrees with the classical tables. [Exhaustive integer sieve](fermat_candidates.cpp) [Wilfrid Keller’s factor table](https://homes.cerias.purdue.edu/~ssw/keller.html)

| \(k\) | Possible divisor equal to 2 modulo 3 in range |
| --- | --- |
| 4 | 65,537 |
| 9 | 2,424,833 |
| 10 | 45,592,577 |
| 11 | 974,849 |
| 12 | 114,689 and 26,017,793 and 63,766,529 |
| 18 | 13,631,489 |
| 19 | 70,525,124,609 |
| 23 | 167,772,161 |

The three distinct factors at \(k=12\) cannot all equal \(p\). For each of the other seven bases the interval enumeration closes for both suppliers and \(a\ge80\). It uses \(e\ge2\), except at 65,537 where \(e\ge8\) follows first. Indeed an odd exponent would supply another 3. If \(e=2\bmod4\), the prime 8,681 divides \(65537^e+1\) and is 2 modulo 3, distinct from the supplier. If \(e=4\bmod8\), the simple prime 17 divides that increment, and its shift supplies \(3^2\).

For \(10\le a<80\) the displayed list permits only \(p=65537\) and \(a=16,48\). At 48 the seed supplies 193, whose successor 97 supplies \(7^2\). At 16 the supplier-11 cover closes at 127. The supplier-5 cover at 2,000 forces increments with total 2-adic valuation at least 24, exceeding the available 17. This excludes every base at least 1,000.

## The remaining finite range of bases

For every prime \(19\le p<1000\) and \(a\ge40\), an ordinary supplier \(s\ge97\) can be excluded uniformly. Remove \(s\) and 3 and retain the other ordinary components, relaxing any requirement imposed by \(s+1\). At cutoff 63 an unseen leaf spending \(s\) has total path loss at most \(2p/(s(p-1))\) summed over all its possible dyadic and \(p\)-power labels. An existing root with such a label in its first new parent already reaches the unseen-child boundary. Multiply the upper bound for a single removed 3 and labels \(p^j\) by

\[
\frac{1+1/97}{1-2p/(97(p-1))}.
\]

Every resulting bound is below two. For each possible smaller prime supplier other than 5 and 11, the exact interval cover closes by 511. The same cover eliminates the cases of no 3 and of 3 supplied by either nonsimple or binary component.

If the supplier is absent from \(B\), then \(a\) is even, since 3 is already paid. Some divisor of \(F_k\) equal to 2 modulo 3 must be the repeated base, since all other seed primes are ordinary and differ from the supplier. For \(19\le p<1000\) direct modular tests leave only 257 and 641. If 641 is repeated, its companion seed prime 6,700,417 forces 3,350,209, which in turn forces both 5 and 335,021. Those two ordinary primes both supply 3.

If the supplier is in the seed it must be 5, since the order of 2 modulo 11 is 10 and \(a\) is even. Remove the label 5 from the remaining forest. At \(a\ge40\) the paid-supplier cover closes through 128,000 for all tested bases apart from \(19,23,41,53,83,97\). For 83 and 97 use \(a\ge100\). An odd exponent at 83 supplies a second 3, and at 97 it forces \(7^2\). An exponent equal to 2 modulo 4 supplies another 5 for either base. At exponent 4 modulo 8 the base 83 forces the simple prime 17 and then \(3^2\), while 97 forces the prime 233 and then another 3. Both paid-supplier covers close with \(e\ge8\).

For \(a<100\) use certified factorizations of \(B\). For each base under test, stop a descending branch at \(p\) and otherwise force each ordinary component. Reject a repeated ordinary demand or a square. If \(p\) is never demanded, the power-of-two argument applies. Otherwise let \(r\) count the copies already demanded, \(L\) be the exact abundance of the binary and forced ordinary components, and \(b=a-\sum_{q\text{ forced}}v_2(q+1)\). There are at most \(b\) further ordinary components, because the repeated component spends at least one binary valuation. Multiply \(L\) by \(1+p^{-\max(2,r)}\) and the abundances of the \(b\) smallest available ordinary primes. If 3 was already demanded, additional primes equal to 2 modulo 3 are ineligible. Negative budgets, lower bounds at least two, or upper bounds below two eliminate every tested pair. The same necessary tests retain 90 and Wall’s fifth example when run at their actual bases. [Certified factors](rank-factors.json)

## Ruling out 7 and 13

Both bases are 1 modulo 3. Whenever an ordinary prime supplies 3 it must divide the even binary exponent’s seed, since that seed has a prime factor equal to 2 modulo 3. The supplier is therefore already paid. At \(a\ge10\), the cases with no ordinary supplier close by 511, and the paid supplier 5 closes by 2,000 for both bases. For any other paid supplier use its abundance at most \(12/11\), together with \(4/3\) for 3. Discard its compulsory ordinary children as requirements, retaining them among the free simple vertices. At cutoff 63 every resulting upper bound is strictly below two. These tests use only \(e\ge2\). They are independent of the event’s earlier Lean search for the 13 branch at \(a=2\bmod4\). [Earlier event proof credited to @aroth01](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.lean)

For \(a<10\), the small-seed test eliminates everything except \(a=6,p=13\). Here the seed \(65=5\cdot13\) forces the simple components 5 and 3. Their abundance together with the binary component is \(13/8\). The repeated component uses at least one more binary valuation, leaving at most three for all further components. If 7 occurs then it spends all three valuations by itself. Otherwise every further ordinary prime is at least 19, since another prime that is 2 modulo 3 would supply a second 3. In the two cases the remaining abundance is at most \((170/169)(8/7)\) or \((170/169)(20/19)^3\), both less than \(16/13\).

## Consequence for the live 17-and-11 case

When 17 is the sole repeated odd prime, its exponent must be even because \(17+1=18\). At \(a\ge6\) the supplier ceiling above also works with \(s\ge71\) and cutoff 63. The cases with no ordinary supplier and with \(s=23,29,41,47,53,59\) all close by 127. For \(a=1,3,5\), respectively, the seed forces 3 with its entire binary budget already spent, a square of 3, or both 3 and 11. At \(a=2\) the seed supplies 5. At \(a=4\), if 3 is absent, at most four ordinary components can occur, each at least 7. If 3 has a supplier \(s\ge23\), at most one further ordinary component can occur. In both cases the elementary upper bound in the replay is below two. Thus exactly one of 5 and 11 must occur, and it supplies 3.

If 11 occurs, then \(4\mid e\) because \(17^2+1\) supplies 5 when \(e=2\bmod4\). The binary exponent is even. Since 11 cannot divide its seed, the seed must contain 17 as a factor equal to 2 modulo 3, giving \(v_2(a)=2\). At \(a=4\) the components 3, 11 and \(17^e\) exhaust the binary budget and none of their increments or the binary shift can supply 11. Therefore \(a\ge12\). At cutoff 2,000 the 36 surviving small forests all contain

\[
3,7,11,13,31,43,61,67,103.
\]

In particular 13 pays for 7, 103 pays for 13, 61 pays for 31 and 43 pays for 11. No other increment can consume any of those four ordinary primes. This applies to the entire 17-and-11 branch, including the open depth-nine event case.

## Parity and binary exponent for the seven bases above 5

If the sole repeated odd prime occurs to **odd** exponent, its base is **3 or 5**. For each of the seven remaining bases, the binary exponent is at least 100. The following table gives necessary conditions. A paid supplier divides the binary seed.

| Repeated base | Unique ordinary supplier of 3 | Binary exponent |
| --- | --- | --- |
| 11, 19, 23, 41, 53 | 5, paid | 2 modulo 4 |
| 17 | 5, paid | 2 modulo 4 |
| 17 | 5 or 11, unpaid | 4 modulo 8 |
| 257 | 5, unpaid | 8 modulo 16 |

At \(a<100\) the certified seed test above eliminates all seven bases except the pairs \((a,p)=(4,17),(8,257)\). For \((4,17)\), the simple primes 3 and its supplier 5 or 11 spend at least three binary valuations, and the repeated component spends at least one. At most one further simple prime can occur, of size at least 7. The abundance is at most \((17/16)(290/289)(8/5)(8/7)<2\). For \((8,257)\) the supplier ceiling works for suppliers at least 97, and the cutoff-511 cover excludes all smaller suppliers except 5, including the alternatives with no ordinary supplier. With 5 the surviving small forests already require at least 11 binary valuations including the repeated component, exceeding the available nine.

For 11 the supplier ceiling excludes all suppliers at least 97 and the individual small covers leave only 5. For 257 the unpaid 11 cover is empty by 2,000 and the paid 5 cover was already empty. For the four other bases besides 17 the preceding medium-base calculation leaves only 5 or 11. A paid supplier must be 5, since 11 cannot divide a seed with even binary exponent. With an unpaid supplier a divisor of the seed equal to 2 modulo 3 must be the repeated prime itself. This forces a Fermat divisor, impossible for 11 since its order of 2 is 10, and impossible for 19, 23, 41 and 53 by the medium-base calculation. For 17 and 257, divisibility of the seed gives the congruences in the table.

For 11, 17, 23, 41, 53 and 257 an odd repeated exponent would supply a second 3. For 19 it would supply another 5 since \(19=-1\bmod 5\) and 5 is already supplied by the binary seed. [Replay of all seven bases](unique_repeat.py)
