import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic
import OMAReductions.R_Erdos1052_erdos_1052_R4

/-! A shifted power with exponent twice an odd number forces an order
divisible by four when its base is 3 or 5 modulo 8. -/
namespace Erdos1052.ShiftedOrderObstruction

private theorem product_one (N : ℕ) (nz : N ≠ 0)
    (primes : ∀ q, q.Prime → q ∣ N → q % 8 = 1) : N % 8 = 1 := by
  induction N using Nat.recOnMul with
  | zero => contradiction
  | one => decide
  | prime p hp => exact primes p hp (dvd_refl _)
  | mul a b ha hb =>
    rw [Nat.mul_mod, ha (by aesop) (fun q prime dv => primes q prime (dvd_mul_of_dvd_left dv b)),
      hb (by aesop) (fun q prime dv => primes q prime (dvd_mul_of_dvd_right dv a))]

theorem four_dvd_order {q : ℕ} (prime : q.Prime) (five : q % 8 = 5) :
    4 ∣ orderOf (2 : ZMod q) := by
  let _ : Fact q.Prime := ⟨prime⟩
  have neq : q ≠ 2 := by omega
  have nz : (2 : ZMod q) ≠ 0 := by
    intro h
    exact neq ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  let r := orderOf (2 : ZMod q)
  obtain ⟨k,hk⟩ := ZMod.orderOf_dvd_card_sub_one nz
  change q - 1 = r * k at hk
  rcases Nat.even_or_odd k with ⟨t,ht⟩ | odd
  · have twice : q - 1 = r * t + r * t := by rwa [ht,Nat.mul_add] at hk
    have half : r ∣ q / 2 := ⟨t,by omega⟩
    have sq := (FiniteField.isSquare_iff (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n]) nz).mpr
      (by simpa [ZMod.card] using orderOf_dvd_iff_pow_eq_one.mp half)
    have := (ZMod.exists_sq_eq_two_iff neq).mp sq
    omega
  · have cop : Nat.Coprime 4 k := (Nat.coprime_two_left.mpr odd).pow_left 2
    exact cop.dvd_of_dvd_mul_right (show 4 ∣ r * k by rw [← hk]; omega)

theorem shifted {x h : ℕ} (base : x % 8 = 3 ∨ x % 8 = 5) (odd : Odd h) :
    ∃ q : ℕ, q.Prime ∧ q % 8 = 5 ∧ q ∣ x ^ (2 * h) + 1 ∧ 4 ∣ orderOf (2 : ZMod q) := by
  let N := (x ^ 2 + 1) / 2
  have residues : ∀ r ∈ Finset.range 16, r % 8 = 3 ∨ r % 8 = 5 → r ^ 2 % 16 = 9 := by decide
  have x2 : x ^ 2 % 16 = 9 := by
    rw [Nat.pow_mod]
    exact residues (x % 16) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega)
  have nres : N % 8 = 5 := by dsimp [N]; omega
  have twice : x ^ 2 + 1 = 2 * N := by dsimp [N]; omega
  have existsQ : ∃ q, q.Prime ∧ q ∣ N ∧ q % 8 = 5 := by
    by_contra! absent
    have one := product_one N (by omega) (by
      intro q prime dvd
      have _ : Fact q.Prime := ⟨prime⟩
      have all : q ∣ x ^ 2 + 1 := twice ▸ dvd_mul_of_dvd_right dvd 2
      have two : q ≠ 2 := by rintro rfl; omega
      have oddq := prime.odd_of_ne_two two
      have eq := (ZMod.natCast_eq_zero_iff _ _).mpr all
      push_cast at eq
      have square : ((x : ZMod q) ^ 2) = -1 := by linear_combination eq
      have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
      have noFive := absent q prime dvd
      obtain ⟨j,hj⟩ := oddq
      omega)
    omega
  obtain ⟨q,prime,dvd,five⟩ := existsQ
  have squareDvd : q ∣ x ^ 2 + 1 := twice ▸ dvd_mul_of_dvd_right dvd 2
  have shiftedDvd : x ^ 2 + 1 ∣ x ^ (2 * h) + 1 := by
    simpa only [one_pow, pow_mul] using odd.nat_add_dvd_pow_add_pow (x ^ 2) 1
  exact ⟨q,prime,five,squareDvd.trans shiftedDvd,four_dvd_order prime five⟩

/-- At odd binary exponent, a component of this form forces four to
divide every common period outside the binary seed. -/
theorem forces_four {n p h m : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (aOdd : Odd (n.factorization 2)) (mem : p ∈ n.primeFactors)
    (base : p % 8 = 3 ∨ p % 8 = 5) (exponent : n.factorization p = 2 * h) (odd : Odd h)
    (period : ∀ q ∈ n.primeFactors.erase 2, ¬ q ∣ 2 ^ n.factorization 2 + 1 →
      orderOf (2 : ZMod q) ∣ m) : 4 ∣ m := by
  obtain ⟨q,prime,five,dvd,four⟩ := shifted base odd
  have two : q ≠ 2 := by omega
  have _ : Fact q.Prime := ⟨prime⟩
  have component : p ^ (2 * h) + 1 ∣ 2 * n := by
    rw [← exponent, ← OMA.R_Erdos1052_erdos_1052_R4.balance_eq perfect, Nat.add_comm]
    exact Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) mem
  have divides := ((Nat.coprime_primes prime Nat.prime_two).mpr two).dvd_of_dvd_mul_left
    (dvd.trans component)
  apply four.trans (period q (Finset.mem_erase.mpr ⟨two,Nat.mem_primeFactors.mpr
    ⟨prime,divides,perfect.2.ne'⟩⟩) ?_)
  intro inSeed
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr inSeed
  push_cast at zero
  have neg : (2 : ZMod q) ^ n.factorization 2 = -1 := by linear_combination zero
  have ord := orderOf_dvd_of_pow_eq_one (show (2 : ZMod q) ^ (n.factorization 2 * 2) = 1 by
    rw [pow_mul,neg]; norm_num)
  have impossible := four.trans ord
  obtain ⟨t,ht⟩ := aOdd
  omega

#print axioms shifted
#print axioms forces_four
end Erdos1052.ShiftedOrderObstruction
