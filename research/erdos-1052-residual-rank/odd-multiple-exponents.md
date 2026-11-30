# Lower exponents in a pair related by an odd multiple

Suppose two unitary perfect numbers have the same repeated odd core and binary exponents $a$ and $b=ma$, with odd $m>1$. For $a\ge3$, the lower exponent must be **even**, and both $2^{a+1}-1$ and $2^{a+2}-3$ must be primes added as simple components. Using the verified GIMPS table, the only actual pair with **$a<84{,}000{,}000$** is **60 and 87,360**. There is no bound on the upper exponent, on the size of either number or on the repeated core. The companion [tripling theorem](tripling-at-a-common-core.md) gives a separate unrestricted result for all multipliers divisible by three, independent of GIMPS.

## Reciprocal weight of a path

Let $X=2^a$. The proof of the tripling theorem constructs a forest for every odd multiplier. Its vertices are added simple primes $p>X$ and its leaves are distinct Mersenne primes $2^t-1$ with $t>a$. Each increment has odd binary valuation and its odd prime divisors are all children in this forest, since every vertex is $1\bmod3$ for $a\ge2$. The total deficit to cover satisfies

$$
 \frac{X-1}{X^2}\le \frac{1-2^{-(b-a)}}{X+1}
 =1-\prod_p\frac p{p+1}\le\sum_p\frac1{p+1}.
$$

Assign each vertex to its smallest descendant leaf. The vertices assigned to one leaf lie on an ancestor path. For a parent $q$ of $p$, $q-1\ge2(p-1)$; hence the entire reciprocal sum on a path starting at $p$ is at most $2/(p-1)$. If a parent differs from $2p-1$, its increment is at least $8p$. Indeed the binary valuation is odd and either at least three, or another odd child larger than $X$ occurs. For $a\ge2$ that other child is at least 5. The remaining path then has reciprocal sum at most $2/(8p-2)$.

If $t=a+1$ is unavailable and $a\ge3$, the sum over every possible leaf is bounded by the sum of $2/(2^t-2)$ for $t\ge a+2$ with spacing two. All eligible exponents are odd primes. Since $2^t\ge32$, the sum is at most $32/(45X)$, below the required $(X-1)/X^2\ge7/(8X)$. Thus $a+1$ must be an odd exponent giving a Mersenne prime. This proves that $a$ must be even.

At even $a\ge6$, write $p=2X-1$ for the compulsory smallest leaf. If its next vertex is absent or differs from $2p-1$, the total sum on its path is at most $1/(2X)+2/(16X-10)$. All other leaves have $t\ge a+3$ with spacing two. Their combined upper bound is $4/[3(4X-1)]$. For $X\ge64$, the second and third terms are at most $13/(100X)$ and $17/(50X)$, respectively. The total is below the required $63/(64X)$. Hence $2p-1=2^{a+2}-3$ is also a compulsory simple prime. At $a=4$ there is no lower solution by the [low-exponent census](small-binary-exponents.md).

## Finite checks with no upper cutoff on the multiplier

For $2\le a\le3000$, the exact rational verifier returns only 2 and 4 as possible lower exponents. It includes the two compulsory primes in its preliminary tests. For finer bounds consider every eligible leaf exponent $a<t<a+31$. A proper divisor or Fermat witness discards a composite. An unrefuted value is included. Along each remaining path grant the smallest parent through twelve steps, until a certified composite prevents that step. Deviating to a larger parent earlier only decreases the bound: the smallest next parent alone contributes $1/(2p)$, whereas the entire alternative tail is at most $2/(8p-2)$. If the path is exhausted just retain the geometric upper bound. For the untreated leaf exponents $t\ge a+31$, grant both parities and their entire geometric sum, at most $4/(2^{a+31}-2)$. [Exact rational verifier](odd_multiple_leaves.py)

For larger $a$, use a short modular certificate at each candidate $a+1$ in the GIMPS table. Suppose that at index $j\ge1$ the candidate $p_j=1+2^{j+1}(X-1)$ is composite, and that every possible leaf exponent after $a+1$ is at least $a+j+4$. The contribution of the path starting at $p_0=2X-1$ is at most

$$
  \frac{1-2^{-j} + 2^{-j-2}}{X-1}.
$$

Here the finite sum allows $p_0,\ldots,p_{j-1}$ and the remaining term bounds the larger parent and its ancestors. If an earlier link is unavailable or an earlier deviation occurs, the same bound still holds by the preceding comparison. Other paths contribute at most $(8/3)2^{-j-4}/(X-1)$, using spacing two for their leaf exponents. Altogether the bound is $(1-(7/12)2^{-j})/(X-1)$. This is strictly less than $(X-1)/X^2$ whenever $a\ge j+2$.

GIMPS reports that all exponents below 84 million were verified on November 16, 2026. Its list contains 51 Mersenne primes below that milestone. Exactly 34 of their exponents give candidate lower exponents $a>3000$. The checker supplies a small proper divisor of a broken link and verifies the requisite gap to the next possible leaf in each case. For the last row the verification milestone itself supplies the lower bound on the next leaf. This extension invokes the published GIMPS verification; the smaller range through 3000 is self-contained. [GIMPS verification milestones](https://www.mersenne.org/report_milestones/) · [GIMPS list](https://www.mersenne.org/primes/) · [Modular replay](gimps_extension_check.py)

The largest broken-link index required by the 34 checks is four. The rational bounds for the compulsory leaf, compulsory parent and broken-link comparison have separate Lean proofs. [Kernel-checked inequalities](LeafPathGap.lean)

At $a=1$ the complete solutions are 6 and 90. Their cores are 1 and 9, and their known complete core classifications leave no larger exponent of the required form. At $a=2$ the sole solution is 60 and the sole odd-multiple extension at its core is 87,360. Exponent 4 has no solution. This proves the stated classification. [Core classifications and references](fixed-cores.md)
