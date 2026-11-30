# A bound for odd binary exponents in one residue class at the core 3¹¹

Let $n$ be unitary perfect with 3 as its only repeated odd prime, of exponent 11. Write $a=v_2(n)$. An earlier checked event submission shows that an odd $a$ must be prime. For prime $a>3$, put $W=(2^a+1)/3$. [Erdős PR 144665](https://github.com/lefttosolve2/open-math-agents/pull/144665)

The finite forest calculation below gives the following restrictions.

- If $a\ge201$, every prime $q\mid W$ congruent to 2 modulo 3 is smaller than $2^{100}$. Every simple odd prime in $n$ congruent to 2 modulo 3 is smaller than $2^{101}$.
- If $a\equiv2\pmod3$, then $a<2^{99}$.
- If $W$ is prime, then $a<2^{99}+2$.

In particular, a prime $a\ge2^{99}+2$ in this core must be 1 modulo 3, with $W$ composite and all its prime factors 1 modulo 3. These statements concern a single odd core. The finite forest calculation is in Python, and the reduction of a prime $W$ uses the [Lean contraction theorem](../ElevenPrimeSeed.lean).

## Removing a binary seed prime

The unitary identity is $2n=(2^a+1)(3^{11}+1)\prod_p(p+1)$, where the product is over all simple odd prime components. For a prime $a>3$, the binary factor is divisible by precisely one copy of 3, as is seen modulo 9. Thus a prime $q\mid W$ is different from 2 and 3. It is simple and the binary factor is its unique supplier. Also $2^a=-1\pmod q$, so 2 has order $2a$ modulo $q$. Of the other divisors of $2a$, the orders 1 and $a$ would give $2^a=1$, and order 2 would force $q=3$. In particular $q\ge2a+1$.

Suppose $q=2\pmod3$. Remove its component from the forest. Its shift spends at least one further copy of 3. The remaining shifts therefore have at most nine of the original eleven copies of 3 to spend, before the forced descendants of the core are accounted for. The removed prime cannot be a child of any retained shift because the binary factor already supplies it. Its children outside the core become free roots in the enlarged forest. This gives the parameter `seed_debits=9`, which divides the available capacity by $3^2$.

Let $Q=2^{100}$. If $q\ge Q$, its oddness gives $q\ge Q+1$. For $a\ge201$, the omitted binary and prime components together contribute at most

$$
(1+2^{-201})(1+1/(Q+1)) < 1+1/Q.
$$

After clearing denominators the strict inequality is $Q(Q+2)<2^{201}$. This is exactly within the factor allowed by `amin=100`. Every retained partial abundance is strictly below 2 because the omitted factors are greater than 1.

## Exhausting the remaining forests

The generator builds a simple prime $p$ from a power of 2, a divisor of its remaining core capacity, and distinct smaller child primes whose product is the remaining part of $p+1$. At a larger cutoff it extends every retained forest consistently with its restriction at the previous cutoff. For the upper bound, assign each unseen parent to the path through its least descendant leaf. A hidden leaf or the first hidden parent of a visible root spends a divisor of the remaining capacity. The products of their actual expenditures divide that capacity. The routine maximizes over all allocations, with the ordinary unconstrained path estimate as an additional upper bound. All abundance comparisons use rational arithmetic. [Enumeration and abundance estimates](../fixed-cores.md) · [Refined path bounds](../core-2187.md)

At cutoff 511 the initial enumeration has 476 distinct surviving forests. The run divided these into 119 disjoint batches of four. Every batch reached zero. The largest cutoff actually used was 9,223,372,036,854,775,808,000, below $Q$. The audit regenerates the 476 initial configurations, checks that every batch followed consecutive cutoffs through its first zero, and matches terminal records to the saved outputs. [Batch results and source hashes](completed.json) · [Audit](audit.py)

This excludes every $q\ge Q$ in the stated residue class. If $a\equiv2\pmod3$ is an odd prime, $a\equiv5\pmod6$. Computing modulo 9 gives $W\equiv2\pmod3$, so $W$ has at least one prime factor $q\equiv2\pmod3$. For $a\ge2^{99}$, that factor would satisfy $q\ge2a+1>Q$, which proves the second bound.

Finally suppose $W=p$ is prime and $a\ge2^{99}+2$. The binary exchange with $k=2$ contracts $n$ to the unitary perfect integer $n/(4p)$ with exponent $a-2$ and the same repeated odd core. The prime $p$ is different from 3 and is simple, so the contraction preserves the exponent at 3 and introduces no repeated primes. The prime-seed theorem gives $a\equiv1\pmod3$ and $a-2$ prime. Thus the contracted example would have an exponent at least $2^{99}$ congruent to 2 modulo 3, contradicting the second bound. [Binary exchange and prime-seed theorem](../ElevenPrimeSeed.lean)

## Bounding all simple primes in the same residue class

Let $p\mid n$ be a simple prime with $p\equiv2\pmod3$ and $p\ge2^{101}$. Trace its unique suppliers upward. A simple supplier of $s$ is at least $2s-1$, because its shift is an even multiple of $s$. Every supplier on this increasing path exceeds $3^{11}+1$, so the core cannot supply any vertex. The finite path ends at a prime supplied by the binary factor.

Remove the entire path. Its first shift and the binary factor spend at least two copies of 3. Every removed vertex had a unique supplier, which was either removed or was the binary factor itself. The children branching off the removed path may therefore become free roots. The same 119 batches cover the residual forest.

Write $s_0=p,s_1,\ldots,s_k$ for the removed path. Then $s_j-1\ge 2^j(p-1)$. More directly, its abundance is at most $(p+1)/(p-1)$. This follows by backward induction since a singleton has abundance $(p+1)/p$, and multiplying $(p+1)/p$ by $(s_1+1)/(s_1-1)$ with $s_1\ge2p-1$ gives at most $(p+1)/(p-1)$.

With $Q=2^{100}$, the integer $2Q$ is even, $2Q+1$ is a multiple of 3, and $2Q+2$ is even. Thus $p\ge2Q+3$, and the path abundance is at most $1+2/(p-1)\le1+1/(Q+1)$. At $a\ge201$ the binary factor again fits within the remaining allowance. The empty forest result proves the claimed bound.

## Replay

Run from the directory containing this file, using an empty work directory for a fresh computation.

```sh
python3 source/sharded_core.py work 177147 debit9 --cut 511 --batch 4
python3 audit.py work > replay.json
diff completed.json replay.json
```
