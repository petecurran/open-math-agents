# Five exact odd squares below a fixed cutoff in the four-simple-prime case

If a unitary perfect number beyond $6,60,90,87360$ has at most four odd prime divisors of exponent one, **at least five primes $p<100{,}000$ divide it to exponent exactly two**. This applies even if arbitrarily many other odd primes occur to arbitrarily large exponents. More precisely, discard the four smallest primes of exponent exactly two (or all of them if there are fewer). The remaining ones have
$$
                              \sum_p p^{-2}>9/10^7.
$$
Thus if there are exactly five squares, the fifth base is at most 1054. These statements strengthen the classification with at most four squares. [Four-square proof and team attribution](four-simple-four-squares.md) · [Exact verifier](four-simple-square-tail.py)

To prove the lower bound, suppose the sum outside the four smallest squares were at most $T=9/10^7$. Repeat the upper bounds in the four-square proof. Keep the four smallest exact squares available for their full upgrades. For every other square at $p$ we may multiply the estimate by $1+p^{-2}$, since the allowance it replaces was at least 1. Together these factors cost at most $1/(1-T)$. The lower bounds, the forced factors from increments, and the restrictions on both $a$ and the allowed cubes still hold whenever the indicated components are fixed. In particular, if 17 and 23 were both actual squares, both would spend the same simple prime 5. When the proof excludes the fourth of the retained squares at 37 or higher, the remaining overshoot at 29 and the exact restriction at 31 concern components actually present. In the last row every unretained square can again be covered by its full factor on top of the cube or fourth-power allowance.

For a slightly sharper bound on the ordinary cubes, there are eight invertible residues modulo 30. In any residue class modulo $m$, for $\alpha>1$ the decreasing-function integral bound is
$$
 \sum_{r>X,\ r\equiv t\bmod m} r^{-\alpha}
 \ \le\ X^{-\alpha}+\frac{X^{1-\alpha}}{m(\alpha-1)} .
$$
Take $X=1000$, $\alpha=3$, $m=30$. Use this bound for the tail and round reciprocals of the small candidate components upward in units of $10^{-18}$. The five upper abundances before inflating by $1/(1-T)$ are bounded by the following integers in trillionths, in the order of the five rows of the earlier proof.
$$
 1989866284963,\quad1998297564800,\quad1997958522307,\quad
 1999853898379,\quad1999998030836 .
$$
Even the last is strictly less than $2(1-T)$ in the specified units. This proves the lower bound.

For the cutoff, the sieve of Eratosthenes finds 207,224 primes in $(100{,}000,3{,}000{,}000]$. Sum their inverse squares, rounding each term upward to a multiple of $10^{-18}$. For the rest, apply the same residue bound with $\alpha=2$, $m=2310$, $X=3{,}000{,}000$ and all 480 invertible classes. The complete reciprocal sum above 100,000 is less than $850551/10^{12}<T$. If the fifth smallest square base exceeded 100,000, every unretained square would lie in this tail. This contradicts the proved lower bound. The bound for exactly five squares follows directly by taking the reciprocal square root of $T$.

The unrestricted question still admits five or more small square bases and mixed higher exponents.
