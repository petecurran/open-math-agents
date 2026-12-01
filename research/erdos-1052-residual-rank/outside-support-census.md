# The size and orders of primes outside the binary seed

For a unitary perfect number $n$ put $a=v_2(n)$ and $S=2^a+1$. Call an odd prime divisor of $n$ outside if it does not divide $S$. The exact enumeration gives the following classifications.

* When every outside prime is at most 1,499, the complete list is $6,60,90,87360,146361946186458562560000$. In particular a sixth number must have an outside prime greater than 1,499. Its prime divisors inside $S$ have no imposed magnitude or exponent limit.
* When every outside prime has multiplicative order at most 75 at base 2, the complete list is $6,60,90,87360$. The orders need not divide any one of the integers up to 75.
* When every outside prime divides $2^d-1$ for some common $1\le d\le500$, the complete list is again $6,60,90,87360$. For the fifth known number the least common period is 2340.

There is also a classification allowing an outside prime of arbitrary size and arbitrary exponent. **If there is at most one outside prime, and every outside prime is supplied by a simple odd prime, the only possibilities are 6 and 60.** Here an odd prime $p$ is supplied by a simple odd prime $r$ when $r$ occurs exactly once in $n$ and $p$ divides $r+1$. The following bounds prove the assertion.

## How much of the binary exponent comes from outside the seed?

For an odd prime $p$ dividing $n$, write $b_p=v_2(p^{v_p(n)}+1)$ and $w_p=v_2(p+1)$. We have $b_p\le w_p$, with equality at odd exponents and $b_p=1$ at even exponents. The product identity gives $\sum b_p=a+1$. Call the seed part of this sum $W$ and the remainder $H$. A seed prime is never 7 modulo 8, by the quadratic characters of 2 and $-1$. Consequently each seed prime has $w_p\le2$. This contribution bound also appears in OortCloudd's work on the event. [Team argument and order-cover bound](outside-order-budget.md)

Every possible seed prime except 3 and 11 satisfies $4^{w_p}\le p$. At these two primes the ratios are $16/3$ and $16/11$. Multiplying over any set of distinct seed primes of product dividing $U$ gives $33\,4^{\sum b_p}\le256U$. Take $U=S$. For $a\ge6$, $256(2^a+1)<33\cdot2^{a+3}$, so $2W\le a+2$ and **$a\le2H$**.

Outside the four smallest known numbers, **$H\ge15$**, with equality only possible at $a=18$. The fifth known number attains equality. For $a\ge31$ the half bound gives $H\ge16$. Below 31, the complete low-exponent census handles $a\le15$ and excludes 17. At $16\le a\le30$ the exact seed factorizations give $a+1-\sum_{p\mid S}w_p\ge15$ except at 17, and equality only at 18. [Low-exponent classification](small-binary-exponents.md) · [Sharpness check](outside_support_weight.py) · [Arithmetic in Lean](OutsideSupportCensus.lean)

## A single large outside contribution

Fix any outside prime $Q$, write $u=b_Q$, and let $h=H-u$. Suppose there is a chain from $Q$ up to a simple seed prime $r$, in which every next prime is simple and its successor is divisible by the previous prime. Then **$a\le4h+12$**.

Put $U=S/r$. The chain has at least one edge. Writing every parent as $k$ times its child minus one gives $r=bQ-c$ for positive $b$ and $0\le c<b$. Every edge multiplier is even. In particular $r\ge2Q-1\ge2^u$ since $2^u\mid Q+1$, including $u=1$. Thus $U<2^{a+1-u}=2^{h+W}$. The seed primes other than $r$ have product dividing $U$, and $b_r\le2$, giving $2^{2W}\le16(256/33)U<2^{h+W+7}$. Hence $W\le h+6$.

Also $u\le a$ since the seed contributes a positive weight. The identity $Ub(Q+1)=2^a+1+U(b+c)$ gives $2^u\mid1+U(b+c)\le2Ub$. From $r\ge b(Q-1)+1$ we have $Ub(Q-1)\le2^a$. Since $Q-1\ge2^{u-1}$, this gives $2u\le a+2$ and $u\le h+W+1$. Combining the two bounds proves the assertion. These identities allow $Q$ itself to have any multiplicity. [Earlier seed-path inequality](forest-weight-gap.md)

If there are no outside primes, the half bound forces $a\le5$. If there is exactly one and some simple odd prime supplies it, that supplier belongs to the seed. The one-edge case gives $a\le12$. The low-exponent census now leaves only the four small numbers to check. At 6 there is no outside prime. At 60 the seed prime 5 supplies the outside prime 3. At 90 the sole outside prime 5 is supplied by the repeated power $3^2$. At 87,360 there are two outside primes, 3 and 7. This proves the claimed unrestricted classification.

More generally, if $a>4h+12$, following any chain of simple suppliers up from $Q$ must eventually reach a repeated odd component at least $2Q-1$. Each step to a simple supplier strictly increases the base, and the binary seed cannot terminate this path by the proved inequality. This necessary condition applies at arbitrary repeated cores.

## Exhaustion for finite outside support

Fix a finite allowed set $P$ of outside prime bases. The half bound yields $a\le\max(5,2\sum_{p\in P}w_p)$. A second bound uses an integer $m>2$. Enlarge $P$ by every odd prime below $2^m$ with even multiplicative order at 2. If $B_m$ is the sum of $w_p$ over this union, every remaining prime is in the seed, weighs at most two, and has at least $m$ bits of logarithmic size. If $j$ such primes occur then $2^{mj}\le 2^a+1<2^{a+1}$, so $mj\le a$. Therefore $(m-2)a\le m(B_m-1)$. The checker selects the smallest bound from $3\le m\le11$ and verifies all seed factorizations through that bound. At fixed $a$ every possible odd prime belongs to $T=P\cup\{p:p\mid S\}$.

There are finitely many admissible exponents at each $p\in T$. Set
$$
 C_p=2^{w_p}\prod_{r\in T,\ r\ne p}r^{v_r(p^{r-1}-1)}.
$$
If $p^e+1$ is supported on $T\cup\{2\}$, it divides $C_pe$. Indeed at an odd $r\ne p$ its valuation is at most that of $p^{2e(r-1)}-1$, which by lifting the exponent is $v_r(p^{r-1}-1)+v_r(e)$. The powers contributed by $e$ at the different primes divide $e$ in product. At 2 use $b_p\le w_p$. For $e\ge6$, $e\le2^{e/2}$, giving $e\le2\operatorname{bitlength}(C_p)$. The Fermat valuations in $C_p$ use modular powers.

Apart from $e=1$, Bang–Zsigmondy applied to the odd base $p$ at index $2e$ supplies an odd prime $r$ of exact order $2e$. It must divide $p^e+1$. Thus the only possible $e>1$ are first exponents with $p^e=-1\bmod r$ among the primes in $T$. The checker forms this finite list and strips each actual successor over $T\cup\{2\}$. For small controls a second algorithm tries every exponent through the elementary lifting bound. [Glasby, Lübeck, Niemeyer and Praeger on primitive divisors](https://research-repository.uwa.edu.au/files/21535004/Glasby_et_al_2017_PRIMITIVE_PRIME_DIVISORS_AND_THE_nTH_CYCLOTOMIC_POLYNOMIAL.pdf)

For each exponent choice, record the prime valuations of $p^e+1$ and subtract $e$ at its own base. Absence contributes the zero vector and is permitted only for bases outside the seed. A choice at every base gives a solution exactly when the vectors sum to the valuations of $2^{a+1}/S$. In each coordinate the other bases can contribute only between the sums of their separate minima and maxima. The checker discards a choice only when the required coordinate is outside that interval. It then branches on all remaining choices at one base, and verifies every completed number directly. The small control also compares the result against enumerating the full Cartesian product of the exponent lists.

For the order cap use the prime divisors of all $2^d-1$ up to the cap. For a common period use just the divisors at that period. Every period up to a cutoff divides a multiple in the top half of the interval, which suffices for the common-period search. Optionally, a large unlisted seed is excluded by a rational abundancy bound. Include its prime divisors through 1000 and the specified outside bases with their forced seed exponents. If the residual is $R$, there are at most $\lfloor\log_2 R/9\rfloor$ other bases, each contributing at most $1002/1001$. An unexcluded, unfactored seed stops the checker.

At the 1,499 prime cutoff the binary ceiling is 596. After binary-weight pruning, 484 exponents reach the support calculation and 6,009 domain-search states suffice for the complete list. At order cap 75 the corresponding counts are 367 and 155. Through common period 500 the checker examines 8,179 period/exponent pairs and 1,039 domain-search states.

The scripts verify every factor product and prove primality using PARI/GP. The supplied factorizations use the Cunningham tables as hints. [Finite-support census](outside_seed_census.py) · [Common periods](common_outside_period_census.py) · [Cunningham project](https://homes.cerias.purdue.edu/~ssw/cun/)

~~~sh
python3 outside_support_weight.py
python3 outside_seed_census.py 7 --gp gp
python3 outside_seed_census.py 1499 --gp gp
python3 outside_seed_census.py 75 --order-file outside-order-factors.json --gp gp
python3 common_outside_period_census.py 500 --gp gp
~~~
