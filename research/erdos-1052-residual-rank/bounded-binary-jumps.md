# A bound on the total growth of the binary exponent under repeated splits

Fix any nonnegative integer K. Start at a unitary perfect number. An odd prime-power component may be split into any number of odd components with the same unitary abundancy. A binary component may be split into a higher binary power and fresh odd components with the same unitary abundancy, provided that this move increases its exponent by at most K. Each move keeps the unchanged cofactor coprime to the replacement.

**There is a constant C(K) such that no chain of these moves can increase the binary exponent by more than C(K) in total.** There is no bound on the number of moves in the statement. Every unitary perfect n has a unitary perfect divisor r admitting no reverse move of these kinds, with v₂(n) ≤ v₂(r)+C(K). Consequently, for every fixed K the full Erdős finiteness problem is equivalent to finiteness of the solutions admitting no such reverse move. For K = 2, one can take C(2) = 57. The finiteness of the remaining solutions is open. [Lean chain and finiteness theorems](BoundedJumpFiniteness.lean)

## What a single move forces

Suppose a binary exponent t increases to a = t+k and the new odd block is u. Let U denote the sum of unitary divisors. Cancellation of the common cofactor and of 2^t gives

```
(2^a+1) U(u) = 2^k (2^t+1) u.
```

Every distinct prime in u contributes an even factor to U(u), so u has at most k distinct primes. Moreover 2^a+1 divides (2^k−1)u, since 2^k(2^t+1) = (2^a+1)+(2^k−1). The number of distinct primes dividing 2^k−1 is at most k. Thus a landing exponent a with 1 ≤ k ≤ K must satisfy ω(2^a+1) ≤ 2K. [Single-move arithmetic](SmallJumpGrowth.lean) [Bound on distinct primes](BoundedJumpFiniteness.lean)

## Periodic runs of forbidden landing exponents

For every H and L, there is a recurring arithmetic progression of intervals of length L on which every exponent a has ω(2^a+1) ≥ H. The following construction works in every positive arithmetic progression and uses lifting the exponent at odd primes. [Lean proof](SeedFactorIntervals.lean)

Given a positive exponent e in a progression with period P, set x = 2^e, B = x+1 and l = 2PB+1. The exponent el is still in the same progression, and B divides x^l+1. The quotient is greater than 1 and coprime to B. Indeed, if an odd prime q divides B, the exponent of q in x^l+1 is its exponent in B plus its exponent in l. The latter is zero. Thus the quotient supplies at least one fresh prime and all previous prime divisors are retained. Iteration gives an exponent with any prescribed minimum number of seed primes.

Suppose intervals of length L have already been constructed at offsets 1 through L from b+Pj. Apply the preceding construction within the progression of next exponents b+Pj+L+1. After finding an exponent e with enough factors, restrict the interval starts to a subprogression with period 2eP. All the new final exponents are odd multiples of e. They retain every divisor of 2^e+1, and the first L offsets retain their previous bounds.

Take L = K and H = 2K+1. A binary jump of at most K cannot cross K consecutive forbidden landing values. An odd split preserves the exponent. Starting at any integer, the next such interval is within a uniformly bounded distance. For the divisor conclusion, each expansion is strict divisibility, so repeated contraction terminates. The equation for bounded binary exponent has only finitely many unitary perfect solutions by the existing fixed-rank theorem and bound on the number of prime factors. [Existing finiteness lemmas](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean)

## Small jumps

For a jump of two there are at most two new odd prime powers. If 15 divides a positive a, then 2^a+1 cannot divide three times the product of two prime powers. For odd a this follows from the divisor 2^15+1 = 9·11·331. For even a, put x = 2^(a/15). The three factors Φ₂(x), Φ₆(x) and Φ₃₀(x) of x^15+1 are pairwise coprime and each exceeds 1. None contributes a factor of 3. The code gives the polynomial identities and checks the exceptional residue modulo 5 directly. Consequently at most fourteen consecutive jumps of two are possible. Once the exponent is at least 3, a jump of one must land at an even exponent, so this switch can occur only once. A direct check of the starting exponents 1 and 2 completes the bound of 57. [Divisibility obstruction](BinarySplitBarrier.lean) [Explicit exponent bound](SmallJumpGrowth.lean)

For K from 3 through 6, a separate exact computation supplies periods 104580, 568287720, 26189659215720 and 6463145900451240, respectively. For each offset it verifies K+1 distinct odd primes dividing the seed and none dividing any of 2^k−1 for 1 ≤ k ≤ K. The periods are certified examples and need not be minimal. The proof for arbitrary K does not depend on these computations. [Certificate search and independent trial-division verifier](jump_interval_certificates.py)
