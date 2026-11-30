# Odd binary exponents through 1499 at the fixed core 3^11

Suppose n is unitary perfect and 3 is its only repeated odd prime, with exponent exactly 11. If the binary exponent a is odd and at most 1499, then **a is either 1259 or 1433**. In particular there is no such odd exponent below 1259. Both remaining exponents are possibilities left by the proof. The finite census does not construct a unitary perfect number at either exponent.

The event's lower bound gives a ≥ 262. Its checker has accepted the separate proof that a is prime. There are 184 primes in [262,1499]. The accompanying data give a short contradiction for 182 of them. Several of these exclusions have also been proved in team reductions, including the seven cases 269 through 383 that survived the earlier 400-sieve. This census combines the finite witnesses independently. [Event lower bound](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean) [Accepted primality submission](https://github.com/lefttosolve2/open-math-agents/pull/144665) [Earlier team sieve](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean)

## How each contradiction works

The product of one plus each exact prime power in n equals 2n. Start from the increment 2^a+1 or 3^11+1. Every prime q greater than 3 dividing the current increment divides n exactly once. Its increment q+1 therefore also occurs in the product. If an odd prime r greater than 3 divides the increments of two distinct components, or its square divides a single increment, then r² divides n. This contradicts the fixed core.

At a = 1031, the seed contains the prime 79445908023117847711350146066567930257. Its increment supplies both 4718069747891 and 298477. Their increments supply 43685830999 and 149239, respectively. Both final increments are divisible by 5, forcing 25 into n. At a = 1459, the prime 3538966647017366178930789720372963502043 leads to 11605549, whose increment is divisible by 25.

Each row records the exponent, the target odd prime, and both paths of component labels. The verifier checks every divisibility and the distinction between one supplier and two, enumerates the whole claimed exponent range, and proves the primality of all 368 distinct numerical primes with PARI/GP. It uses no primality claim from the factor tables. Factor hints were obtained from the Cunningham Project. [Certificate data](eleven-prime-range.json) [Replay program](verify_eleven_prime_range.py) [Cunningham main tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) [PARI primality documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#isprime)

With Python and PARI/GP available, run the following command in this directory.

```sh
python3 verify_eleven_prime_range.py
```

The quotients (2^1259+1)/3 and (2^1433+1)/3 are listed as unfactored composites in the November 2026 Cunningham table. Neither has a factor witness in this census. Even exponents and the unbounded prime range remain separate cases. [Cunningham main tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt)
