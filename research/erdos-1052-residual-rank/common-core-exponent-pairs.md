# Comparing two binary exponents at an arbitrary common repeated odd core

Take any unitary perfect number outside the five known examples. Among binary exponents from 1 through 150, **at most two** can occur at its repeated odd core. If two occur they are one of

$$
(29,31),\quad(41,43),\quad(59,61),\quad(77,79),\quad
(99,101),\quad(125,127).
$$

In every surviving pair $(a,b)$ the higher solution is exactly the lower one multiplied by $4(2^b+1)/3$. The six pairs are necessary alternatives. Establishing a new unitary perfect number would require an actual completion. The argument also proves that any solution at binary exponent **16** has $65537^2\mid n$, and any at **23** has $2796203^2\mid n$.

The team's @itsrainingmani proposed comparing two completions at one repeated odd core in live note 808259. The following calculation cancels the core entirely. The shift from an odd prime to factors of its increment also appears in Graham's work. [Live team board](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [Graham, 1989](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) · [Replay](core_exponent_pairs.py)

## The difference of supports is unique

Put $X_p=(p+1)/p$ for odd primes $p$. The rationals $2$ and all $X_p$ are multiplicatively independent. In a finite purported relation choose the largest odd prime $p$ with a nonzero exponent of $X_p$. No smaller odd prime or its increment is divisible by $p$, so the $p$-valuation detects this exponent. Once these exponents vanish the power of 2 must vanish too.

Starting with $M=2^a+1$, expand each occurrence of an odd prime $p$ into $(p+1)/X_p$. Every odd prime dividing $p+1$ is smaller than $p$. The process terminates with an exact identity

$$
  1+2^{-a}=2^{w_a}\prod_p X_p^{-m_a(p)} .
$$

The $m_a(p)$ are nonnegative integers with finite support. Let $S_a,S_b$ be the sets of odd primes occurring exactly once in two solutions with the same repeated odd prime powers. Cancelling that core and comparing the unique expansions gives

$$
  w_a=w_b,\qquad
  {\bf1}_{S_b}(p)-{\bf1}_{S_a}(p)=m_b(p)-m_a(p)\quad\text{for every }p.
$$

The difference must be $-1,0,$ or $1$. A minus determines a prime present exactly once at $a$ and absent at $b$. A plus determines the reverse. At each end, multiply its binary seed by the increments of the compulsory simple primes. An absent prime cannot divide the product, and a compulsory simple prime cannot divide it twice.

## The finite comparison

The replay certifies the factorizations, checks each signature identity by rational multiplication and compares all 11,175 pairs through 150. Equality of weights and unit-sized changes leave 88 pairs. The exact support valuations leave 48. The previously classified cores $1,9,625$ account for all five known examples and are fully solved. Any other core has $a\ge16$ and excludes $17,19,21$ by the unrestricted census. Exactly twelve of the 48 pairs have both exponents in this remaining range. [Fixed-core classifications and earlier sources](fixed-cores.md) · [Low-exponent census](small-binary-exponents.md)

Six of the twelve include removals. For each, start the ordered census at the lower exponent with every removed prime already fixed to exponent one. All remaining primes and powers are allowed. The cases $(34,39),(34,41),(34,43),(37,40),(39,41),(39,43)$ close after 426, 1,045, 1,045, 467, 266 and 266 nodes respectively, with zero open branches or solutions. The six surviving pairs listed above have disjoint endpoints and a single added prime. At a fixed exponent and core there is also at most one simple support by the same multiplicative independence. Thus even counting solutions, at most two occur in this range at any core outside the three classified ones.

## Inclusion and removal

When only one prime $p$ is added, with $d=b-a>0$, cancellation gives

$$
 (2^d-1)p=2^b+1 .
$$

If $d\ge3$, reducing $b$ modulo $d$ gives a positive residue candidate $2^{b\bmod d}+1<2^d-1$, contrary to divisibility. Thus $d=1$ or $2$. In the first case $p=2^b+1$ prime forces $b$ a power of 2. In the second case $b$ is odd and $p=(2^b+1)/3$; a proper nontrivial divisor of a composite odd $b$ gives a proper factor of this quotient. Conversely, whenever the displayed $p$ is prime, removing an exact component $p$ from a solution at $b$ and reducing the binary exponent by $d$ yields a solution at $a$. This follows by substitution in the abundance product, provided $a\ge1$. At $b=16,23$ the primes $65537,2796203$ necessarily divide the respective binary seeds. Their predecessors 15 and 21 have no solutions. Therefore these primes occur to exponent at least two. [Lean checks of the transfer identities](CommonCoreTransfer.lean)

There is also a restriction valid for arbitrary increases $a<b$ with $S_a\subset S_b$. Every added prime exceeds $2^a$, since its abundance factor cannot exceed $(1+2^{-a})/(1+2^{-b})<1+2^{-a}$. In the product of the added factors, each added prime is supplied once, either by the new seed or by the increment of a larger added prime. A common component cannot supply it because the prime is absent at $a$. Consequently the reduced denominator of the added abundance is the product of its distinct seed roots, namely $(2^b+1)/\gcd(2^a+1,2^b+1)$. If $b\le2a$, two roots already have product greater than $2^b+1$, so this quotient must be a prime. Also no increment of a parent can contain two added children: a parent is at most $2^b+1$, and $(2^a+1)^2>2^b+2$. All added primes consequently form a single decreasing chain from that root.

To replay the comparison run `python3 core_exponent_pairs.py 150 --check-mixed`. The comparison and exhaustive searches are written computer-assisted arguments. The selected transfer identities have separate Lean checks. A uniform bound on the exponents at every core remains open.
