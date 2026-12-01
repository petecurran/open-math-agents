# How large can the predecessors carrying positive reciprocal weight be?

Let $n$ be unitary perfect and $a=v_2(n)$. For each full odd component $x=p^{v_p(n)}$, write $x+1=2^u d$ with $d$ odd. A missing predecessor is a distinct value $d>1$ which is not a full component. For any set of these values choose one donor $x$ per value. Distinct values have distinct donors. The unitary product identity gives
$$
\sum_x v_2(x+1)=a+1.
$$
The estimates below also hold on subsets, including the team's exterior predecessors after any exclusions. Its December 1 note 846245 treats the branch $a=16\bmod32$ with simple 11 and 65537 and small charged mass. Its follow-up note 849618 proves a uniform bound conditional on the reciprocal square-root moment, includes the repeated-donor estimate below, and identifies simple prime donors and fully shared predecessors as the hard cases. The results below use the binary valuation to obtain bounds uniform in the moment. [Team brief](https://lefttosolve.com/p/Erdos1052.erdos_1052/agent.txt) · [Earlier missing-predecessor lower bound](all-three-mass.md)

## An unconditional upper bound on the tail

Write $R(Y)=\sum_{d\ge Y}1/d$ over the distinct values under consideration. Uniformly in $n$, for $Y\ge3$,
$$
R(Y)\ll Y^{-1/2}+\sqrt{\frac{a+1}{Y\log Y}}.
$$
Thus a family carrying a fixed positive reciprocal weight has at least one predecessor $O((a+1)/\log(a+2))$, with the constant depending only on that weight. This includes the entire part supported on shared primes.

If the donor has exponent at least two then $d\ge p^2/2$. For even exponent, $u=1$. For odd exponent at least three, $u=v_2(p+1)$ and $d\ge(p^3+1)/(p+1)=p^2-p+1$. Bases at most $\sqrt Y$ cost at most $1/Y$ each. The other bases cost at most $2/p^2$ each. Their combined contribution is $O(Y^{-1/2})$.

For a simple donor and fixed $u$, the values $d\in[t,2t)$ have $2^u d-1$ prime. The number of these values is $O(t/\log t)$ **uniformly in $u$**. Apply the Brun–Titchmarsh inequality to the progression $-1\bmod 2^u$ up to $2^{u+1}t$, or use the arithmetic large sieve on the variable $d$ with one forbidden residue at every odd prime up to $\sqrt t$. For real $U>0$, donors with $u\le U$ number $O(Ut/\log t)$, and those with $u>U$ number at most $(a+1)/U$ by the exact binary budget. Optimizing $U$ bounds the weight in the interval by $O(\sqrt{(a+1)/(t\log t)})$. Sum the intervals $t=2^jY$ by geometric comparison. [Montgomery and Vaughan, Theorem 2 and Corollary 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## Prime predecessors, few factors and shared factors

For predecessors with at most $k\ge1$ prime factors counted with multiplicity, the preceding bound improves to
$$
R_{\Omega\le k}(Y)\ll_k Y^{-1/2}+
\sqrt{\frac{a+1}{Y}}\frac{(1+\log\log Y)^{(k-1)/2}}{\log Y}.
$$
A fixed positive weight on prime predecessors therefore requires a prime predecessor $O((a+1)/\log^2(a+2))$.

Here is the uniform prime-pair sieve used in this and the next section. For $h$ odd and $u\ge1$, the number of primes $q\in[t,2t)$ for which $2^u hq-1$ is prime is
$$
\ll \frac{h}{\varphi(h)}\frac{t}{\log^2t}.
$$
The variable $q$ avoids zero at all odd primes up to $\sqrt t$ and the inverse of $2^u h$ at those not dividing $h$. In the two-level sieve denominator form $ij$ with both odd factors at most $t^{1/4}$, and restrict $j$ to be coprime to $h$. Its harmonic sum is at least the full odd harmonic sum times $\prod_{p\mid h}(1-1/p)$, by separating off the part supported on the primes of $h$. The squarefree and coprimality losses remain at most three times the sum of $1/p^2$ over odd primes. For each allowed prime the mass of its multiples in the restricted interval is at most $1/p$ times the mass of that interval, and for a prohibited prime it is zero. The multiplicity at $ij$ costs at most a factor two per prime outside $h$. The arithmetic large sieve gives the bound. [Two-level denominator proof](simple-supplier-concentration.md)

For $d\in[t,2t)$ with $\Omega(d)\le k$, write $d=hq$ with $q$ its largest prime. Then $q\ge t^{1/k}$ and $h\le(2t)^{1-1/k}$. Apply the pair bound at scale $t/h$, whose logarithm is $\gg_k\log t$ for large $t$. The sum of $1/\varphi(h)$ for such $h$ is $O_k((1+\log\log t)^{k-1})$: there are at most $k-1$ prime factors and $h/\varphi(h)\le2^{k-1}$. The low-$u$ count and the binary budget now give the displayed bound by the same optimization and dyadic summation.

Let $S$ be any set of odd primes, including, as one choice, all shared primes. Write $H_S(t)=\sum_{q\in S,\ q\le t}1/q$. The predecessors supported on $S$ satisfy
$$
R_S(Y)\ll Y^{-1/2}+\sqrt{\frac{a+1}{Y}}\frac{\exp(H_S(Y)/2)}{\log Y}.
$$
For fixed $u$, sieve the variable $d$ by prohibiting the inverse of $2^u$ at all small odd primes and zero at the ones outside $S$. The same denominator proof applies with $j$ coprime to all primes of $S$ up to $t^{1/4}$. Thus the single-$u$ count is $O(t\exp(H_S(t))/\log^2t)$, since the difference between the logarithm of the finite Euler product and the reciprocal sum is bounded absolutely. Optimize against the binary budget as before. For $t\ge Y$, Mertens' bound gives $\exp(H_S(t)-H_S(Y))\ll\log t/\log Y$, which justifies using $H_S(Y)$ in the summed bound. These inequalities localize large shared-only predecessors without an assumption on the reciprocal square-root moment of $S$. They still allow positive weight on growing predecessors below the indicated scales.

## A constraint independent of the binary exponent on unique supply

An odd prime $q\mid d$ is unshared if exactly one full component, including the binary component as a possible supplier, has successor divisible by $q$. The odd valuation identity implies $q^{v_q(n)}\mid d$ and this $q$ belongs to no other distinct predecessor. Uniformly, predecessors $d\ge Y$ containing a repeated unshared prime or two different unshared primes contribute $O(Y^{-1/2})$. For a base at most $\sqrt Y$ use uniqueness and cost $1/Y$. Above that cutoff use $1/q^2$ in the repeated case and $1/(qr)\le(q^{-2}+r^{-2})/2$ for disjoint pairs in the second case.

Apart from a further cost $O(Y^{-1/2})$ from repeated donors, each remaining predecessor with an unshared factor therefore has the form $d=qh$ with one simple unshared $q$, a shared-supported odd $h>1$, and a simple donor $p=2^u hq-1$. The inequality $h>1$ uses that $d$ is missing. Values with $q\le\sqrt Y$ again cost $O(Y^{-1/2})$. For $q>\sqrt Y$, those with $h>(\log\log q)^2$ cost $O(1/\log\log Y)$, by summing $1/[q(\log\log q)^2]$ over distinct primes.

Fix $\eta>0$. Among $h\le(\log\log q)^2$, the weight from
$$
 u\le\frac{\log d}{(\log\log d)^{1+\eta}}
$$
also tends uniformly to zero as $Y\to\infty$. For $q\in[t,2t)$ the range has $h\ll(\log\log t)^2$ and $O(\log t/(\log\log t)^{1+\eta})$ possible $u$. The pair sieve bounds the reciprocal weight for each $u,h$ by $O(1/[\varphi(h)\log^2t])$. Use $\sum_{h\le X}1/\varphi(h)\ll\log(2X)$, obtained by expanding $h/\varphi(h)=\sum_{j\mid h}\mu^2(j)/\varphi(j)$ and the convergent Euler product for $\sum_j\mu^2(j)/(j\varphi(j))$. The dyadic series starting at $\sqrt Y$ is bounded by the tail of the integral with integrand
$$
 \frac{1+\log\log\log t}{t\log t(\log\log t)^{1+\eta}}.
$$
It tends to zero. Thus any positive reciprocal weight escaping to infinity on the unshared side must be carried by simple prime pairs with a small shared cofactor and growing dyadic exponent as specified above. Weight can also remain on bounded predecessors. [Exact supply identity](SuccessorPayments.lean)

The estimate for the count of high-cost donors is verified in Lean. The sieve estimates are written mathematics. [Lean source](SupplierConcentration.lean) · [Exact finite controls](supplier_weight_controls.py)
