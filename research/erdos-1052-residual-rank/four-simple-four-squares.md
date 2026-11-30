# Four simple odd primes and four exact odd squares

The unitary perfect numbers with at most four odd primes of exponent one and at most four odd primes of exponent two are exactly **6, 60, 90 and 87,360**. There is no bound on the number, size, or exponents of the other odd prime powers. Thus every additional solution in the team's four-simple-prime case requires at least five distinct *exact squares*, as well as an odd exponent greater than one by the team's separate argument.

This builds on @Baseball6438's November 30 team notes 800900 and 801026, which identified the four simple primes and forced an odd exponent in the remaining cofactor. The notes classified the case of a perfect-power cofactor. The argument below also handles mixed exponents under the square-count hypothesis. The final numerical bounds have two implementations. [Event board](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [Integer and rational verifier](four-simple-four-squares.py) · [Lean arithmetic certificate](FourSimpleSquares.lean)

## Reducing to the simple support

Outside the four listed numbers, $a=v_2(n)\ge11$ by Subbarao's small-exponent classification. The following is the team's support argument. The full odd square baseline is $\prod_{p>2}(1+p^{-2})=12/\pi^2<11/9$, by the Euler products at 2 and 4. Each simple prime upgrades its baseline by $U(p)=(p^2+p)/(p^2+1)$, decreasing for $p\ge3$. If 3 or 5 is missing as a simple component, the largest four available upgrades have bases $(5,7,11,13)$ or $(3,7,11,13)$. Each upper bound, multiplied by $(1+2^{-11})11/9$, is less than 2. Since $5+1$ spends the only factor of 3, $a$ is even and every other simple prime besides 3 and 5 must be 1 modulo 3. If 7 or 13 is missing, use $(3,5,13,19)$ or $(3,5,7,19)$ in the same test. Again both upper bounds are less than 2. Hence the simple bases are $3,5,7,13$, their combined abundance is $128/65$, and $a\ge12$. [Wall, section 2, p. 116](https://doi.org/10.4153/CMB-1975-021-9)

## Bounding four possible squares

For every remaining odd base allow an abundance $1+p^{-3}$, including absent bases in this upper bound. An exact square at $p$ upgrades this by $(p^3+p)/(p^3+1)$. This multiplier decreases for integers $p\ge2$, since the positive cross-product difference at $p$ and $p+1$ is $2p^3-2p-2$. Thus any candidate set of at most four exact squares can be bounded by a list of four bases whose entries are no larger, in increasing order. The fictitious list need not itself occur in a solution.

| Case | Bases used for the four square factors | Lower bound for $a$ | Abundance upper bound, rounded up |
|---|---|---:|---:|
| 11 is absent as a square | 17, 19, 23, 29 | 12 | 1.989867 |
| 17 is absent as a square | 11, 19, 23, 29 | 12 | 1.998299 |
| 19 is absent after forcing 17 | 11, 17, 29, 31 | 12 | 1.997960 |
| Fourth square absent or at least 37 | 11, 17, 19, 37 | 16 | 1.999855 |
| Fourth square at 31, with the exclusions below | 11, 17, 19, 31 | 20 | 1.999999 |

In the third and fourth rows, $17^2+1$ and $23^2+1$ both supply 5; only one can occur because 5 is simple. With $17^2$ fixed, its increment supplies the full 5. This forces $4\mid a$, since $a=2\bmod4$ would supply another 5 from $2^a+1$. Once $11^2,17^2,19^2$ are fixed, their increments force the additional bases $61,29,181$. If $a=12$, the binary increment forces the further base 241, since $2^{12}+1=17\cdot241$. The four simple increments spend seven factors of 2, the three square increments spend three, and the four additional bases spend at least four. This exceeds $a+1=13$. Hence $a\ge16$.

The fourth row leaves just 29 or 31 as the fourth square. With 29 the product of the eight prescribed odd abundances already exceeds 2. With 31 denote their product by $B$. The inequality $B(1+2^{-16})>2$ forces $a\ge20$. All four simple bases have been fully supplied by increments of the eight fixed components: 3 by 5, 7 by 13, 5 by $17^2$, and 13 by $31^2$. Therefore every other component's increment is coprime to $3\cdot5\cdot7\cdot13$. For a remaining prime $p$, its exponent is at least three if it occurs. If $p^3+1$ is not coprime to that product, or if $B(1+p^{-3})\ge2$, use the improved upper allowance $1+p^{-4}$. This gives the final row.

For each row take the four named square factors and the four simple factors exactly. For every remaining odd prime $p\le1000$, let $d=p^3$ or the indicated $p^4$. Bound the sum of reciprocal components in trillionths by adding $\lceil10^{12}/d\rceil$. For primes above 1000 use $\sum_{m>1000}m^{-3}\le1/(2\cdot1000^2)$. If the resulting upper sum is $t<1$, the remaining abundance is at most $1/(1-t)$ by multiplying the geometric series, or by the product inequality $\prod(1-z_i)\ge1-\sum z_i$. This treats arbitrarily many remaining prime powers. Both implementations check the strict comparisons with 2 without rounding down. Direct substitution verifies the four listed solutions.

The four-simple-prime question with at least five exact squares and mixed higher exponents remains open.
