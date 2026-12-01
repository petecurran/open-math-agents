# Exhausting the remaining twelve-prime patterns

The previous exact abundance calculation and repeated-three search reduce any unitary perfect number with exactly twelve distinct odd prime bases to 57 disjoint patterns at 3, 5, 7, 11 and 13. Every pattern has the full component 3. The driver below recomputes the patterns from the price inequalities. It then searches all not-yet-fixed components, allowing arbitrary prime bases and exponents. [Earlier proof and replay](twelve-prime-ternary-restriction.md) · [Driver](twelve_prime_cases.py)

The ordered component search carries a positive integer gap $2P-D$, where $P$ is the product of installed powers and $D$ the product of their successors. If $s>0$ more powers are needed, at least one is at most $T=\lfloor2Ps/(2P-D)\rfloor-1$. Indeed if the least remaining power is $x$, the product of $1-1/(x_i+1)$ over those powers is $D/(2P)$ and is at least $1-s/(x+1)$. Known prime divisors of installed successors have to be included among the components. The search uses previously certified routines for the prime-power tests, binary seed divisors, and large successor factors. [Ordered search](distinct_odd_components.py)

With a specified interval of exponents, an absent base is prohibited and a required base is compulsory. The minimum full power assigned to each compulsory base respects its lower exponent, its outstanding valuation and the current lower bound for the least power. A simultaneous abundance upper bound assigns each free component a different available prime base: scan small powers in increasing order, take the first permitted power of each admissible base, and bound every unfilled slot by the next value beyond the scan. Any actual arrangement gives at most that abundance.

If all bases have been named, every remaining successor factors entirely over those bases. Enumerate each compulsory power up to $T$ and divide its successor exactly. If one or two free bases are still available and the binary component has not been installed, let $H$ be $v_2(D)$ plus the sum of $v_2(p+1)$ over all compulsory odd bases. Each such base contributes at most $v_2(p+1)$, including even exponents. Write $f$ for the number of free bases. If every free base is at most $T+1$, the binary exponent $a$ obeys
$$
a+1\le H+f\lfloor\log_2(T+2)\rfloor .
$$
Enumerate binary exponents through this bound. Above it, some free base exceeds $T+1$, and the least remaining power cannot be binary. With $f=1$ it is a compulsory odd power and its successor is smooth over the named bases. With $f=2$ it is either compulsory, or a free power with successor smooth over the named bases. The large free base cannot divide a successor at most $T+1$. Both searches strictly increase the number of installed components. These changes are enabled by the optional exponent domains. The earlier unrestricted search remains available.

## Independent replay

Run in the research directory with assertions enabled, a C++17 compiler, GMP, and PARI/GP. For a single pattern append its zero-based index to the last command. The default covers every pattern, checks through seven odd primes as controls, and fails on either an unresolved branch or a solution. The lifting sieve recomputes its exceptions from all primes through 125 million.

~~~sh
g++ -O3 -std=c++17 fermat_lifts.cpp -o /tmp/erdos1052-lifts
g++ -O3 -std=c++17 residual_prime_sieve.cpp -lgmpxx -lgmp -o /tmp/erdos1052-debt
python3 twelve_prime_cases.py --lift-checker /tmp/erdos1052-lifts --debt-checker /tmp/erdos1052-debt
~~~
