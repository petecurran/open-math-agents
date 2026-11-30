# Recurring gaps in the binary exponents of unitary perfect numbers with few repeated primes

Fix a length L, a bound H, and a cutoff M. There is an arithmetic progression of starting points for blocks of L consecutive exponents such that every unitary perfect number with binary exponent in one of these blocks has **more than H distinct odd prime divisors above M whose squares divide it**. Thus any family with at most H such primes misses every exponent in every block. The statement applies even if the identity of the repeated primes varies with the number. [Lean theorem `repeated_prime_gaps`](ForcedPrimePowers.lean)

The construction also works with any chosen power E in place of the square. Each offset in a block has a fixed set of large primes whose E-th powers divide every candidate at that offset in every recurrence. The sets for different offsets are disjoint. Exponents outside these blocks remain possible. The result gives no upper bound on the last possible exponent.

## Construction

Write a for the exponent of 2 in a unitary perfect number n. The product formula for the sum of unitary divisors implies that the odd seed 2^a+1 divides 2n when a is positive. Its odd prime powers therefore divide n. [Event product formula](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean)

In any positive progression of exponents with period P, choose e so that 2^e+1 has many distinct prime factors. This uses the earlier elementary lifting argument. Discard primes below a cutoff larger than both M and 2P. For each remaining q we want q^E in the next seed. Let Q be the product of their E-th powers. Since Q is coprime to 2P, Euler's theorem supplies a positive multiple l of Q congruent to 1 modulo 2P (for example Q raised to the totient of 2P). The exponent el is in the original progression. For each chosen odd q, lifting the exponent gives v_q(2^(el)+1) = v_q(2^e+1)+v_q(l). This forces all the desired powers simultaneously. [Progression lemma](ForcedPrimePowers.lean) [Earlier distinct-prime construction](SeedFactorIntervals.lean)

To build consecutive offsets, start with the progression already obtained for the first L offsets. Search its next offset using the preceding construction. Restrict the progression so that all subsequent exponents at the new offset are odd multiples of the first one found. This retains its entire seed as a divisor and preserves all previous offsets. If one prime q divides seeds at two offsets with separation d, then q divides 2^d−1. Requiring q greater than 2^L makes the chosen sets disjoint.

## An explicit exclusion

For a number whose only possible repeated odd prime is 3, the consecutive exponents 170 and 171 are both excluded, and the same pair recurs every 3420 exponents. At the first offset, 25 divides the seed because 10 divides the exponent with odd quotient and 25 divides 2^10+1. At the second, 361 divides the seed because 171 divides the exponent with odd quotient and 361 divides 2^171+1. The constraints force a repeated 5 and a repeated 19, respectively. The formal theorem `sole_three_gap` checks these witnesses. The odd exponent in each pair is composite, so this example leaves the prime-exponent branch of the fixed 3^11 case open. [Lean verification](ForcedPrimePowers.lean)
