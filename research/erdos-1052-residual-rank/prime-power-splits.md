# Which prime-power components of a unitary perfect number can split?

Write U for the sum of all unitary divisors. A prime power x has U(x)/x = (x+1)/x. Replacing x by a product u with the same ratio preserves unitary perfection whenever the unchanged cofactor is coprime to both blocks. Throughout, a split adds at least one distinct prime. The two pieces of a split into two are coprime prime powers.

## All splits into two components

Suppose x = p^t is replaced by two prime powers y and z. Equality of ratios gives yz = x(y+z+1). Consequently both y and z exceed x, and one of them is a higher power of p. Write it as p^(t+k), and write the other piece as q^j. The exact condition is

```
p^(t+k) + 1 = (p^k − 1) q^j.
```

Reduce p^(t+k) modulo p^k−1. It has the same residue as p^r with 0 ≤ r < k. Hence p^k−1 ≤ p^(k−1)+1, giving (p−1)p^(k−1) ≤ 2. The only possible pairs (p,k) are (2,1), (2,2), and (3,1). The binary alternatives were treated in the earlier exchange note. [Full classification](PrimePowerSplit.lean) [Binary cases](binary-expansions.md)

For p = 3, the landing exponent a = t+1 is **a power of two**. The new prime q is 2 modulo 3 and j is odd. To prove the restriction on a, write a = 2^b d with d odd, and put x = 3^(2^b). Then x+1 divides x^d+1 = 2q^j, so x+1 = 2q^s with s positive. Lifting the exponent gives j = s + v_q(d), whence x^d+1 ≤ (x+1)d. For x ≥ 3 and d ≥ 2 the opposite strict inequality follows by induction. Thus d = 1. The Lean proof also verifies that each admissible replacement preserves perfection. [Ternary case](TernarySplit.lean)

For the five known unitary perfect numbers the only splits into two components are 6 to 60 and 6 to 90. Every further unitary perfect number would imply a further one admitting no inverse split into two. [Lean proof](SplitPrimitives.lean)

## Odd components may split into arbitrarily many pieces

Consider all splits of one odd component into any number of odd prime-power components, together with splits of a binary component into two components. Call a solution irreducible here if none of these moves can be reversed. **Every unitary perfect n has an irreducible unitary perfect divisor r with v₂(n) ≤ v₂(r)+7.** Consequently the full Erdős finiteness assertion is equivalent to finiteness of these irreducible solutions. The number of irreducible solutions remains open. [Divisor, exponent bound, and finiteness equivalence](OddMultiSplit.lean)

An odd split preserves the binary exponent. For a binary split, the earlier rank restricts which exponents can follow each other. At exponent 1 the remaining increase is at most 7, at 2 it is at most 6, and for larger exponents it is at most 5. An even exponent of at least 4 permits no binary split. The proof uses a nonincreasing explicit upper bound on the final exponent. Each inverse move passes to a proper divisor, so descent terminates. Finiteness at bounded binary exponent follows from the merged bound on the number of prime factors and the fixed-rank finiteness theorem. [Upstream lemmas](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean)

There is also a restriction on the original odd component for every arity. If p^t splits, then t is odd and **either p = 3 or p is 7 modulo 8**. Indeed 2 to the number of output components divides 1+p^t. When there are at least three components, 8 divides 1+p^t, forcing the congruence. With exactly two components the base classification above forces p = 3. [Lean proof](OddSplitBases.lean)

## Exact searches from the five known solutions

* Across all five numbers, the only odd split, allowing arbitrarily many new components, is 6 to 90, obtained by replacing 3 with 9 and 5. In particular, any sixth solution has a sixth irreducible divisor for the moves used in the finiteness equivalence. The last assertion combines the Lean descent with this exact computation and the checked classification of binary splits into two. [Exact integer replay](known_odd_splits.py)
* For a binary component split into three pieces there is also exactly one move from the known five. Replacing 4 with 64, 7 and 13 takes 60 to 87360. The finiteness equivalence above permits binary splits into two pieces; the three-piece computation is a separate exclusion from those five starting values. [Exact integer replay](known_binary_three.py)

Both scripts use integer arithmetic and rational numbers. To enumerate odd splits, bound the number of pieces by v₂(x+1). With remaining ratio N/D and h pieces, the smallest candidate z satisfies D(z+1)^h ≥ Nz^h. For the last two pieces z and w, factor the integer ND and enumerate ( (N−D)z−D )( (N−D)w−D ) = ND. Test coprimality with the unchanged cofactor and between the new pieces. The powers 9, 49 and 125 can replace 7 in a coprime cofactor, providing one positive control.

For the binary three-piece check, set x = 2^t. The new power of 2 is at least 4x because each of the two odd pieces contributes to its exponent increase. At least one odd piece z is below 4x, since three factors each at least 4x give insufficient abundance. For each z the same two-factor divisor identity bounds the remaining binary power; testing its possible exponents gives the complete list.
