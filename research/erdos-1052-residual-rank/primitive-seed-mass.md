# How much can the binary seed contribute?

Let $a=v_2(n)>0$ for a unitary perfect number, and call the odd primes dividing $2^a+1$ its binary seed primes. A seed prime is primitive here when the multiplicative order of 2 modulo it is exactly $2a$. A shared odd prime divides the increments of at least two different exact prime-power components of $n$. Write the reciprocal mass of a prime set $S$ as $H(S)=\sum_{p\in S}1/p$.

## An explicit restriction for every sufficiently large binary exponent

For every unitary perfect number with $a\ge2^{42}$, the shared primes **outside the primitive seed** have reciprocal mass greater than $1/(2\cdot10^{11})$. In particular, the subclass in which all shared odd primes are primitive seed primes is finite. This conclusion combines a kernel-checked estimate with the [computer-assisted shared-prime lower bound](shared-prime-bound.md) and [Subbarao and Warren's fixed-exponent finiteness theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf).

To obtain the estimate, let $S$ be any set of primitive seed primes. Its size is at most $a$, since $2^{|S|}\le\prod_{p\in S}p\le2^a+1<2^{a+1}$. Each such prime has the form $2aj+1$ for a different positive integer $j$. Sorting the indices gives
$$
2aH(S)\le H_a=\sum_{j=1}^{a}1/j\le 1+\log a.
$$
For every integer $b\ge0$ with $2^b\le a$, this gives $H(S)\le(b+1)/2^{b+1}$, by applying $\log x\le x-1$ to $x=a/2^b$. The Lean proof verifies the multiplicative-order condition, prime count, distinct-index harmonic bound, real inequality, and subtraction from the shared mass. The forest lower bound on total shared mass exceeds $10^{-11}$. Taking $b=42$ leaves the stated amount. [Lean proof](PrimitiveSeedMass.lean)

There is a stronger numerical consequence for the twelve exact repeated cores $9,27,49,81,125,169,225,289,343,361,441,529$. Let $L$ consist of all other repeated odd primes. At $a\ge4096$, the members of $L$ outside the primitive seed have mass **greater than $1/2500$**. The existing forest estimate gives $H(L)>1/500$, and $1/500-13/8192>1/2500$. Thus for each of these cores there are finitely many unitary perfect numbers whose other repeated odd primes are all primitive seeds. For the four additional exact cores $25,121,243,625$, the same reasoning with $a\ge2^{76}$ and $H(L)>10^{-21}$ leaves more than $1/(3\cdot10^{21})$ outside the primitive seed. These assertions allow any number of other repeated primes and any exponents at those primes. [Exact-core forest estimates](sparse-core-tail.md)

At the three exact cores $3^7$, $3^7\,11^2$, and $3^5\,181^2$ there is a different consequence. If every other repeated prime is a primitive seed and $a\ge2^{116}$, their total mass is at most $117/2^{117}<2^{-110}$. The existing stability theorem then gives $2^{14}\mid a$ and requires an additional repeated prime of order $2^{v_2(a)+1}$. Its order must also be $2a$ by hypothesis. Consequently **$a$ is a power of two**. The unrestricted case at these cores remains open. [Three-core stability calculation](three-core-stability.md)

## All seed primes when the binary exponent has a large power of two

Write $a=2^ku$ with $u$ odd, let $r$ count the distinct prime factors of $u$, and put $L=\log(r+2)$. With absolute implied constants, the entire binary seed satisfies
$$
H(\{p:p\mid2^a+1\})\ll 2^{-k} L\bigl(1+\log(k+2+L)\bigr).
$$
Consequently, if $k$ tends to infinity and at most $1/(2\cdot10^{11})$ of the shared reciprocal mass comes from **nonseed** primes, then
$$
r+2\ge\exp\!\left(c\,\frac{2^k}{k+1}\right)
$$
for some absolute $c>0$. This gives a restriction on the factorization of $a$ itself, allowing arbitrary multiplicities at all odd primes of $a$ and $n$. It gives no absolute bound on $a$.

Here are the analytic details. For $m\ge2$ let $T(m)$ be the sum of reciprocals of odd primes at which 2 has order exactly $m$. They divide $2^m-1$, so there are at most $m$ such primes. Those bigger than $m^2$ contribute at most $1/m$. Up to $2m$ there is at most one prime in the progression $1\bmod m$. For $2m<t\le m^2$ the Brun–Titchmarsh bound for that progression is $O(t/(\varphi(m)\log(t/m)))$. Partial summation up to $m^2$ gives
$$
T(m)\ll \frac{1+\log\log(3m)}{\varphi(m)}.
$$
Erdős, Kiss and Pomerance use the same progression estimate in their treatment of Mersenne prime divisors, including the prime-index case. [Montgomery and Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) [Erdős, Kiss and Pomerance, On prime divisors of Mersenne numbers](https://math.dartmouth.edu/~carlp/PDF/paper80.pdf)

The orders arising in $2^a+1$ have the form $2^{k+1}d$ with $d\mid u$. Weight these divisors by $1/\varphi(d)$, with total weight $Z$. Its local factor at $p\mid u$ is at most $1+p/(p-1)^2=(1-1/p)^{-1}(1+1/(p(p-1)))$. The second factors have bounded product. By Mertens' theorem the first factors have product $O(L)$, since this product increases on replacing the primes by the first $r$ primes, and the $r$-th prime is $O(r\log(r+2))$. Thus $Z\ll L$.

Under the weights normalized by $Z$, the mean of $\log d$ is at most $\sum_{p\mid u}p^2\log p/(p-1)^3$. This follows by extending the local sum over exponents to infinity. The last sum is $O(L)$ by $\sum_{p\le y}(\log p)/(p-1)\ll\log y$ and monotonicity of $(\log p)/(p-1)$. Now sum the bound on $T(2^{k+1}d)$ and apply concavity of the logarithm to the normalized average of $\log(\log 3+(k+1)\log2+\log d)$. This proves the displayed seed estimate. If seed mass is bounded below, either $L\ge2^k$, or the last logarithm in the upper bound is $O(k+1)$. Both alternatives imply the lower bound on $r+2$ above. This analytic part is a written proof.

An elementary version gives explicit exclusions for odd prime-power exponents. If $a=\ell^t$ with $\ell$ an odd prime, all seed primes except 3 have order $2\ell^j$ for $1\le j\le t$. The elementary estimate $T(m)\le (1+\log m)/m$ follows from the same spacing and the cardinality bound used above. Summing the geometric series gives
$$
H(\{p\mid 2^a+1:p\ne3\})\le
\frac{1+\log 2}{2(\ell-1)}+\frac{\ell\log\ell}{2(\ell-1)^2}.
$$
The bound decreases for $\ell\ge3$ and is below $1/500$ for $\ell\ge4096$. For instance $\log 2<1$, $\log 4096<12$, and $1/4095+6\cdot4096/4095^2<1/500$. Thus, for any of the twelve listed cores, if 3 is prescribed or simple and all other repeated primes divide the binary seed, no exponent $a=\ell^t$ with $\ell\ge4096$ is possible, whatever $t\ge1$. Here the condition on 3 means exactly that it does not belong to the additional-repeated-prime set $L$.

## An integer bound on the number of seed primes

For any $X\ge1$, the number of seed primes at most $X$ is at most $\tau(2a)\lfloor\sqrt X\rfloor$, where $\tau$ counts positive divisors. In fact for a fixed order $m$ the number $c$ of primes at most $X$ is at most $m$, since their product divides $2^m-1$. They have distinct positive progression indices $(p-1)/m\le X/m$, giving $mc\le X$. Hence $c^2\le X$. The orders divide $2a$, which gives the assertion. If $N$ is the total seed prime count, the following entirely integer estimate also holds, interpreting a negative exponent on the left as zero.
$$
(X+1)^{\max(0,N-\tau(2a)\lfloor\sqrt X\rfloor)}\le 2^a+1.
$$
Lean verifies both inequalities for every $a>0$ and every subset of its seed prime divisors. [Lean proof](SmallSeedPrimes.lean)

For each fixed $0<\epsilon<1$, choose $X=\lfloor a^{2-\epsilon}\rfloor$. The small primes number at most $a^{1-\epsilon/2+o(1)}$ using $\tau(2a)=a^{o(1)}$. Bounding the product of the larger primes by $2^a+1$ and then letting $\epsilon$ decrease to zero gives
$$
\limsup_{a\to\infty}\frac{\omega(2^a+1)\log a}{a}\le\frac{\log 2}{2}.
$$
Partial summation of the small-prime count likewise gives $\sum_{p\mid 2^a+1,\ p>X}1/p\le 2\tau(2a)/\sqrt X$ for real $X\ge1$. In particular the reciprocal mass of seed primes exceeding $a^\epsilon$ tends to zero for every fixed $\epsilon>0$. The count estimate still grows with $a$, leaving the team's uniform seed-count question open. [Divisor-function bound](https://ramanujan.sirinudi.org/Volumes/published/ram15.html)
