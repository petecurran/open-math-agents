# No unitary perfect number has exactly thirteen distinct odd prime factors

Write $n=2^a\prod_{p>2}p^{e_p}$, with the product over its odd prime factors. If there are thirteen such primes then $a\ge12$, because each of their successors spends at least one of the $a+1$ binary valuations in the unitary product. Also $3\mid n$, by the independent lower bound of 1,102 odd prime factors when 3 is absent. [Three-free bound](three-free-odd-prime-count.md)

When $e_3=1$ there is just one full component $x$ with $x+1$ divisible by 3. Its successor pays exactly one factor of 3. Among the fourteen full components one is 3, this $x$ is $2\bmod3$, and every other component is $1\bmod3$. Divide the unitary product identity $\prod(y+1)=2n$ by three and reduce modulo three. The successor of 3 is 4, the twelve other ordinary successors multiply to $(-1)^{12}=1$, and $2n/3=1\bmod3$. Hence $(x+1)/3=1\bmod3$, or **$x=2\bmod9$**. No simple odd prime or other full component besides 3 can be $5$ or $8\bmod9$. The argument works for every odd count of odd primes, and the unique supplier may be binary.

## Finite certificate

The valuation-price upper bound enumerates all 625 choices of exponent ranges at 5, 7, 11 and 13 for each range at 3. At every ordinary prime the upper bound is the larger of its discounted simple abundance and the abundance of its square. For $e_3=1$ the simple weight is discarded in the two forbidden residue classes. The binary abundance is at most $4097/4096$. The thirteenth highest eligible weight exceeds the upper bound for any prime beyond the cutoff 1,300. Exact rational arithmetic certifies each price exclusion. [Valuation-price construction](twelve-prime-ternary-restriction.md) · [Thirteen-prime price certificate](thirteen_prime_abundance.py)

| Exponent at 3 | Surviving patterns | Calls in the complete pilot |
| --- | ---: | ---: |
| 1 | 27 | 1,019,123 |
| 2 | 2 | 8 |
| At least 3 | 8 | 9,445 |

The ordered search exhausts every one of these 37 cases and returns no solutions. None has a deferred state. Its only bounds on the other primes or exponents come from the unitary product and the exact count. This computer-assisted result is specific to the count thirteen. The general finiteness assertion remains open. [Coverage of the ordered search](twelve-prime-case-search.md)

Compile the two helpers as in the linked search instructions. The following command regenerates all three price partitions and checks every remaining case (PARI/GP must be on the path, or use the driver's GP option).

~~~sh
python3 twelve_prime_cases.py --count 13 --lift-checker /tmp/erdos1052-lifts --debt-checker /tmp/erdos1052-debt
~~~
