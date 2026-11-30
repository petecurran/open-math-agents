# Finiteness with an arbitrary-length chain of simple odd components

Fix a positive odd integer m. There are only finitely many unitary perfect numbers of the form

```
n = 2^a m q₁ ⋯ qₛ,    s ≥ 1,
```

where the qᵢ are distinct odd primes coprime to m and, for each i ≥ 2, the odd part of qᵢ+1 equals qᵢ₋₁. The first prime, the number of primes, all intervening powers of two, and the binary exponent may vary. The fixed cofactor m can contain any number of primes with any multiplicities. The formal theorem is `finite_single_chain`. The case of unrestricted odd components still admits multiple branches. [Lean theorem](SingleChainFiniteness.lean)

The event team already proved the single-chain obstruction. The earlier reduction credits @manolosake for the infinite-chain argument and establishes a one-sided rational gap for a finite prime path together with boundedly many other prime powers. The proof here gives a direct derivation of the fixed-cofactor finiteness statement. [Earlier team reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R3.H2.R1.lean) [Fixed-core contribution](https://github.com/lefttosolve2/open-math-agents/pull/50276)

## Why an arbitrarily long chain cannot work

Write q₁+1 as 2^h b with b odd. Read each step qᵢ = 2^h qᵢ₋₁−1 one doubling at a time, beginning at b. At a position that emits an odd prime, subtract 1 after doubling. Denote the intermediate integers by V₀,…,V_H and the product of emitted primes by u. Telescoping gives U(u)V_H = 2^H b u, where U is the sum of unitary divisors. The unitary perfect identity becomes

```
(2^a+1) A 2^H = 2^(a+1) m V_H,       A = U(m)b.
```

The endpoint V_H is a prime larger than b. Consequently b divides m. There are only finitely many possible b, so fix one of them. Since m and V_H are odd, H ≤ a+1. The identity now gives 0 < 2m V_H − A2^H ≤ 2A. [Telescoping and divisibility](SingleChainFiniteness.lean)

In any such path and at any earlier position k, the total effect of the remaining subtractions is less than 2^(H−k). Therefore V_H ≤ 2^(H−k)V_k < V_H+2^(H−k). If 2^(H−k)>2A, these inequalities and the endpoint bound force the exact integer

```
V_k = floor(A 2^k / (2m)) + 1.
```

Every odd V_k at a positive position must be a prime. The following arithmetic fact gives a position at which that is impossible. It bounds H for fixed m and b. The identity then bounds a, since 2^a ≤ A2^H. The event's bounded-binary-exponent theorem gives finiteness of n. [Path and endpoint bounds](PrimePathBound.lean) [Event finiteness result](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean)

## The arithmetic obstruction

For positive integers A and D, the sequence w(k)=floor(A2^k/D)+1 has an odd composite value at some positive position. Powers of 2 in D can be removed by shifting the index. Take D odd. If all terms after an index were even, each would be exactly twice its predecessor. The positive integer Dw(k)−A2^k would then double at each step despite being at most D. Hence some arbitrarily late term w is odd and greater than 1.

Choose such a term at j ≥ 1. Euler's theorem gives a positive t with 2^t=1+Dw v for a positive integer v. Thus w(j+t)=w(1+A2^j v). This is an odd proper multiple of w, providing the forbidden position. [Lean proof](DyadicPrimePath.lean)
