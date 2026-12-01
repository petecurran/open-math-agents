# Exactly twelve odd prime factors forces three to occur once

If a unitary perfect number has exactly twelve distinct odd prime factors, then **$3\parallel n$**. Among the possible exponents at 5, 7, 11 and 13, only 57 initial cases in the accompanying certificate remain. This is a restriction on the first count beyond the team's complete classification at eleven.

When three is absent, [the coprime-to-three count](three-free-odd-prime-count.md) already requires at least 1,102 odd prime factors. For all other cases write $a=v_2(n)$. Each of the twelve odd components pays at least one power of two, so $a\ge11$. Use $1+2^{-11}$ as an upper bound on the binary contribution.

For 5, 7, 11 and 13 subdivide each exponent into zero, one, two, three through six, and at least seven. This gives 625 combinations. At 3 use the three initial ranges one, two, and at least three. Apply the rational multiplier argument of the [larger count certificate](three-free-odd-prime-count.md) to all five primes. Since the present case is divisible by three, both parity options are allowed at **every** ordinary prime. The 12th largest ordinary weight among the primes up to 1,300 exceeds $1+1/1301$ for every choice of multipliers used; this covers every larger prime. Known successors of tracked components with specified exponent pay into the five tracked valuation budgets first. A data row provides only trial multipliers. The checker recomputes every inequality and verifies exactly which cases remain. [Checker](twelve_prime_abundance.py)

| Exponent of 3 | Incompatible fixed successors | Excluded by abundance | Remaining exponent cases |
| --- | ---: | ---: | ---: |
| One | 144 | 424 | 57 |
| Two | 235 | 389 | 1 |
| At least three | 125 | 495 | 5 |

When the exponent at three is two, the only remaining case makes all four other tracked primes simple. When the exponent at three is at least three, all remaining cases make 5 and 7 simple, and at least one of 11 and 13 simple. Reapplying the inequalities at exponent at least five leaves only the case where all four are simple. Thus every candidate with repeated three belongs to one of five exhaustive searches. Four start with exact components $3^e,5,7,r$ for $e=3,4$ and $r=11,13$. The fifth starts only with the exact components $5,7,11,13$, allowing every exponent at 3. These starts enlarge the relevant exponent classes.

The existing distinct-component search closes all five starts, leaving neither a solution nor an outstanding state. Their respective recursive call counts are 14, 1, 69, 81 and 2,957. The checker first reconstructs 90 and 87,360 from selected mandatory components as positive controls. [Finite search](twelve_prime_ternary_replay.py) · [Underlying enumeration](distinct_odd_components.py)

The remaining 57 cases with exactly one three are saved in the data used by the checker. They do not establish the full twelve-prime exclusion.

~~~sh
python3 twelve_prime_abundance.py
python3 twelve_prime_ternary_replay.py --gp gp
~~~
