# Unitary perfect numbers with a small residual prime count

Let $n$ be a unitary perfect number, $a=v_2(n)$, and $T=n/[2^a(2^a+1)]$. The integer $T$ consists of the odd part left after removing the factor $2^a+1$ supplied by the binary component.

The only solutions with at most **six distinct prime divisors** of $T$ are **6, 60, 90 and 87,360**. This covers every binary exponent. Any further solution must have at least seven distinct residual primes. The unrestricted finiteness problem remains open.

The only solutions in which all but one odd prime can have their orders of 2 dividing twice a common prime power are **6, 60 and 90**. The exceptional prime is arbitrary and the prime power can be arbitrarily large. For 87,360 two exceptions are necessary and sufficient when the common prime power is a power of two. [Proof and exact arithmetic checks](one-exception-period.md)

Allowing **two** exceptional odd primes gives exactly **6, 60, 90 and 87,360**. The last number occurs precisely when the prime power is a power of 2 or 3, with a sufficiently large exponent. [Two-exception classification](two-exception-period.md)

Independently of the residual prime count, **all five known unitary perfect numbers are the complete list** when the product of the repeated odd prime-power components is at most **625**. This independently verifies cases of @ubuwaits’s earlier fixed-core classification. [Fixed-core classification](fixed-cores.md)

If the exponent of 2 is 4,096 modulo 8,192, every solution has at least six repeated odd prime bases, whose exact prime powers have product exceeding $5\cdot10^{70}$. [Proof and prime certificates](fermat-twelve.md)

Three outstanding cases in the earlier census have empty solution sets, $3^7$, $3^7\cdot11^2$, and $3^5\cdot181^2$. This completes the five-number classification through core 20,000. [All-exponent exclusions](core-2187.md)

At each of those three prescribed cores, allowing arbitrarily many other repeated primes with reciprocal sum at most $2^{-110}$ forces $16384\mid a$. At least one extra repeated prime divides the Fermat number indexed by $v_2(a)$ and has even exponent in the unitary perfect number. [Proof and modular checks](three-core-stability.md)

For arbitrary cores, prime factors shared by an even exponent and its binary increment obey a joint multiplicity bound. At an odd exponent the prime factors in residue class two modulo three give an exponential lower bound for the repeated odd core. For core $3^{11}$ at most two factors of an odd exponent, counting multiplicity, can be 3 or primes above $2^{54}$ congruent to two modulo three. [Number-theoretic argument, Lean proof and interval replay](seed-prime-lifting.md)

For the two cores $3^7$ and $3^7\cdot139^2$, equality of unitary abundancies forces 31 and an ordinary prime whose shift supplies it. [Exchange argument and Lean proof](block-exchanges.md)

For twelve prescribed choices of repeated components, the finiteness argument also allows arbitrarily many further repeated primes whose reciprocals sum to at most $1/500$. Every solution in these families has binary exponent below 40. A second bound of 120 covers all prescribed cores through 625 when the additional reciprocal sum is at most $10^{-21}$. [Additional repeated primes](sparse-core-tail.md)

The [even-exponent proof](even-rank-proof.txt) and [odd-exponent proof](odd-rank-proof.txt) first bound the size of the possible residual primes and the exponent $a$. They then enumerate the remaining prime-power components using exact rational arithmetic. The result is a written, computer-assisted proof. The event has issued no Lean verdict for this classification.

If exactly one odd prime is repeated, its base belongs to **3, 5, 11, 17, 19, 23, 41, 53 or 257**. If its exponent is odd, its base is 3 or 5. Each of the seven other bases requires binary exponent at least 100. In the event’s 17-and-11 case, seven further specific small primes are compulsory besides 3 and 11. [Single repeated prime proof and replay](unique-repeat.md)

When 11 occurs alongside the sole repeated base 17 and its exponent is 512 times an odd number, some prime divisor of the depth-nine cofactor forces a further ordinary prime above one hundred trillion. All divisors of the cofactor together supply at most 488 copies of 17. [Depth-nine proof and replay](depth-nine-forest.md)

If one repeated prime is outside those nine and all the others have reciprocal sum at most $10^{-35}$, one of the others must divide the Fermat number indexed by the binary exponent, and 5 must be the unique supplier of 3. [Additional repeated prime in a Fermat number](sparse-fermat.md)

A separate argument handles any number of prime factors. An odd prime is shared when it divides the increments of two distinct exact prime-power components of $n$, including the binary component. The only unitary perfect numbers with no shared odd prime are **6, 60 and 87,360**. The proof also gives restrictions when the shared primes have small reciprocal sum. [Proof and attribution to Graham](suppliers.md)

For every other unitary perfect number the sum of the reciprocals of its shared odd primes exceeds $10^{-11}$. The calculation covers every binary exponent and allows arbitrarily many prime factors. [Proof and finite forest enumeration](shared-prime-bound.md)

Combining that forest estimate with Kevin Ford's sieve theorem bounds the least shared prime by an absolute power of $\log(a+3)$. If the least shared prime grows without bound along a family, the reciprocal sum of shared primes must diverge, and some shared prime must eventually have more suppliers than any prescribed fixed power of that prime. [Sieve argument and hypotheses](least-shared-prime.md)

An infinite family with bounded residual rank would require a single fixed odd prime to receive unboundedly many distinct suppliers. When every prime has at most polynomially many suppliers in its size, arbitrarily many residual primes must occur below bounds independent of the binary exponent. [Residual-prime limits](residual-limits.md)

A [Lean proof](SuccessorHeight.lean) gives a bound at every depth of a chain starting at a divisor of $2^a+1$, where each next entry divides its predecessor plus one with cofactor at least two. If $a\ge2$, the last entry $q\ge2$, and $2^u\mid q+1$ for $u\ge3$, then $2u\le a+1$.

For fixed bounds on the number of distinct orders away from the binary seed and the number of odd prime bases in the binary exponent, finiteness also follows if each fixed odd prime has a bound on its own multiplicity in that exponent. The bounds may grow arbitrarily with the prime. The proof extends the team's bounded-order theorem to exponents such as $2^k\ell^\ell$, whose odd-part divisor count can grow without bound. [Proof and earlier team theorem](outside-orders.md)

Lean verifies the $2^k\ell^\ell$ example end to end, including the case where the exponent of $\ell$ has an arbitrary bound depending on $k$ and $\ell$. More generally, only finitely many unitary perfect numbers have all their odd prime orders in a bounded number of geometric progressions whose lengths have fixed bounds depending on the progression parameters. [Binary exponent theorem](PrimePowerOutsideFiniteness.lean) · [General order theorem](GeometricOrderFiniteness.lean)

For every solution with binary exponent $a\ge2^{42}$, shared odd primes outside the primitive binary seed have reciprocal sum greater than $1/(2\cdot10^{11})$. A separate integer estimate bounds the number of seed primes at most $X$ by $\tau(2a)\lfloor\sqrt X\rfloor$. [Bounds, Lean proofs and fixed-core consequences](primitive-seed-mass.md)

The only unitary perfect numbers with even binary exponent $a$ for which every odd prime order divides $2a$ are **60 and 87,360**. The proof bounds the total binary valuation from primes whose orders divide a given integer, then reduces the classification to four explicit exponents. [Proof, Lean inputs and arithmetic replay](outside-order-budget.md)

For every unitary perfect number, the least even multiple of the orders outside the binary seed is at least its binary exponent $a$. Equality occurs precisely at 60 and 87,360. For each fixed $\varepsilon>0$ there are only finitely many solutions for which that least even multiple is at most $(2-\varepsilon)a$. [Classification and valuation argument](even-outside-period.md)

## Reproduce the calculation

Run these commands from this directory with standard Python 3.10 or later and assertions enabled.

```sh
python3 fixed_certificate.py
python3 quant_replay.py
python3 unrestricted_four.py
python3 odd_four.py
python3 odd_five_search.py
python3 collision_check.py
python3 rank_classify.py
python3 even_six_finite.py
python3 core_cases.py
python3 extended_cores.py
python3 three_core_stability.py
python3 ternary_eleven.py
python3 fermat_twelve.py
python3 sparse_core_tail.py
python3 unique_repeat.py
python3 forest_frontier.py
python3 even_five_supplier.py
```

The finite searches list the surviving binary exponents and the classified solutions. As a positive control the rank classifier also recovers 146361946186458562560000 when the search allows eight residual primes. The factor archive provides trial factors. The checker verifies their products and proves the required primes by trial division or Lucas's criterion. The last command checks the 20,457 intervals needed for unbounded even exponents and can take several minutes.

The earlier [fixed-support argument](fixed-done.txt) and [quantitative tail argument](quant-result.txt) were shared with the Left to Solve team on Erdős #1052. This work builds on the team's residual decomposition, especially the contributions of @jeffreywong7 and @N0t-Matt. The two main exact censuses also received separate Python replays during development.
