# When three distinct simple primes must divide the binary seed

Let a unitary perfect number have binary exponent $a$ and let $c$ be the product of all of its odd prime powers with exponent at least two. If $c\le 10^{12}$ and the odd part of $a$ has at least three prime factors counted with multiplicity, **at least three distinct primes dividing $2^a+1$ occur exactly once in the number**. The number, its binary exponent, and the count of all remaining simple primes have no imposed upper limits. The bound on $c$ and the condition on $a$ are both assumptions.

Assume there are at most two such primes. Remove the two smallest odd factors $p\le r$ counted with multiplicity from $a$ and write $s=a/(pr)$. The remaining $s$ is divisible by an odd prime at least $r$. The [seed allocation bound](seed-root-allocation.md) gives $2^s+1\le c$. Thus $s\le39$ and $p\le r\le$ the least odd prime of $s$. This yields a finite and unique enumeration of possible binary exponents.

The three integer factors of $2^a+1$ used by the search are $2^s+1$, $(2^{sp}+1)/(2^s+1)$ and $(2^a+1)/(2^{sp}+1)$. One whole factor must divide $c$, because each of the at most two simple primes can occur in only one factor. For each possible whole factor with prime decomposition $\prod q^e$, enumerate all powerful odd multiples of $\prod q^{\max(e,2)}$ through the cutoff. The [powerful-core generator](single_seed_powerful.py) has an independent direct check through 50,001. Multiple ways to generate the same core and exponent are collapsed.

For each core, cancel its available prime factors across the three seed factors by successive gcds. If a residual still shares a prime with the core, this exceeds its available valuation. At most two residuals can exceed one. If there are two, each must be a distinct prime. A failed Fermat congruence proves compositeness and eliminates a case. Passing congruences only sends a case to exact factorization.

Across the 99 exponents that admitted an initial powerful multiple, the program checked 588,088 pairs of an exponent and a core. Eight exponents reached full seed factorization. Matching the required exponents at the repeated primes and allowing at most two other seed primes left the following exact counts.

| Binary exponent | Core assignments |
| ---: | ---: |
| 27 | 116,919 |
| 45 | 1,521 |
| 54 | 4 |
| 63 | 322 |
| 117 | 3 |

The complete forced-prime calculation for each of the 118,769 assignments returned no unitary perfect number. Factor products are verified and large reported primes receive recursive Lucas primality checks. The exact completion test reconstructs each of the five known examples as controls. The argument that the complete set of forced primes suffices appears in the [one-simple-prime census](seed-root-allocation.md). The full computation runs with `python3 two_seed_powerful.py`. [Verification code](two_seed_powerful.py)
