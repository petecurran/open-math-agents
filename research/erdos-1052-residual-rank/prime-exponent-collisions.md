# Odd prime squares forced by the exponent of 2

Let $n$ be a unitary perfect number and write $a$ for its exponent of 2. For each row, if $a$ is an odd multiple of any divisor in the first column, at least the stated number of distinct odd primes have their squares dividing $n$.

| Divisor of the odd exponent | Lower bound |
| --- | --- |
| 523 | 7 |
| 929, 1361 | 6 |
| 83, 397, 881, 1181, 1201, 1289 | 4 |

The bounds allow all other prime factors and all multiplicities in $n$. They restrict which binary exponents are possible when the number of repeated odd primes is bounded. They leave the unrestricted finiteness question open.

## How to check a row

The product of $q^e+1$ over all exact prime powers $q^e$ of a unitary perfect number equals $2n$. If $a/d$ is odd, then $2^d+1$ divides the factor $2^a+1$. Each odd prime divisor of $2^d+1$ therefore divides $n$. When such a prime $q$ occurs exactly once in $n$, every odd prime dividing $q+1$ divides $n$ as well.

Follow this rule along a list of primes, starting from the binary factor. If any prime on the list repeats in $n$, its square already divides $n$. Otherwise every step reaches the next listed prime. A certificate row gives two such paths and a terminal prime $p$. If the paths end at different sources, each supplies a factor of $p$. If they end at the same source, its increment is divisible by $p^2$. Either way at least one prime in the paths or the terminal $p$ has its square dividing $n$.

For example, $499$ divides $2^{83}+1$ and $499+1=500$ is divisible by $5^2$. Every permitted $n$ with $a$ an odd multiple of 83 therefore has $499^2$ or $5^2$ dividing it. The other three certificates for 83 involve disjoint sets of primes. The 523 row uses 16 sets. An exhaustive search checks that every choice of six primes misses at least one of them. [Certificate data](prime-exponent-collisions.json)

Run `python verify_prime_exponent_collisions.py` with PARI/GP on the executable path, or pass `--gp /path/to/gp`. The checker uses exact integer divisibility, proves every required primality with PARI's `isprime`, and enumerates covers by recursively choosing a prime from an uncovered set. It reuses the primality helper from the bounded exponent search. [Verifier](verify_prime_exponent_collisions.py) [Primality helper](verify_eleven_prime_range.py)
