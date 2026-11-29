import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Exchange odd blocks of equal unitary abundancy in Erdős #1052.

The divisor-product identity is @adammcarter’s R1 lemma. The coprime-product
argument follows the event's SevenCoreExchange in R2.H2.R18. The ternary
blocks below have common abundancy 256/243. -/

namespace Erdos1052.FriendlyBlocks
open OMA.R_Erdos1052_erdos_1052_R1

def U (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)

theorem perfect_iff {n : ℕ} (hn : 0 < n) : IsUnitaryPerfect n ↔ U n = 2*n := by
  unfold U
  rw [← sum_udiv_eq_prod hn.ne', sum_udiv_eq_sum_proper_add hn.ne']
  change ((_ = n) ∧ 0 < n) ↔ _ = _
  omega

theorem U_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    U (a*b) = U a * U b := by
  unfold U
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hnot := Finset.disjoint_left.mp h.disjoint_primeFactors hp
    have hnd : ¬ p ∣ b := fun d => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,hb⟩)
    simp [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd]
  · apply Finset.prod_congr rfl
    intro p hp
    have hnot := Finset.disjoint_left.mp h.symm.disjoint_primeFactors hp
    have hnd : ¬ p ∣ a := fun d => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,ha⟩)
    simp [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd]

theorem exchange {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ham : a.Coprime m) (hbm : b.Coprime m) (heq : U a * b = U b * a) :
    IsUnitaryPerfect (a*m) ↔ IsUnitaryPerfect (b*m) := by
  by_cases hz : m=0
  · simp [hz]
  have hm := Nat.pos_of_ne_zero hz
  rw [perfect_iff (Nat.mul_pos ha hm), perfect_iff (Nat.mul_pos hb hm),
      U_mul ha.ne' hz ham, U_mul hb.ne' hz hbm]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      a * (U b * U m) = (U a * U m) * b := by rw [← Nat.mul_assoc, Nat.mul_comm a (U b), ← heq]; ring
      _ = a * (2 * (b*m)) := by rw [h]; ring
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hb
    calc
      b * (U a * U m) = (U b * U m) * a := by rw [← Nat.mul_assoc, Nat.mul_comm b (U a), heq]; ring
      _ = b * (2 * (a*m)) := by rw [h]; ring

private theorem U_pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    U (p^k) = 1+p^k := by
  simp [U, Nat.primeFactors_pow p hk, hp.primeFactors, hp.factorization_pow]

private theorem U_prime {p : ℕ} (hp : p.Prime) : U p = 1+p := by
  simpa using U_pp (k:=1) hp (by decide)

def fiveBlock : ℕ := 3^5 * 31 * 61

def sevenBlock : ℕ := 3^7 * 23 * 137 * 547

theorem ternary {m : ℕ} (h5 : fiveBlock.Coprime m) (h7 : sevenBlock.Coprime m) :
    IsUnitaryPerfect (fiveBlock*m) ↔ IsUnitaryPerfect (sevenBlock*m) := by
  apply exchange (by decide) (by decide) h5 h7
  unfold fiveBlock sevenBlock
  repeat' rw [U_mul (by decide) (by decide) (by decide)]
  rw [U_pp (by decide : Nat.Prime 3) (by decide), U_pp (by decide : Nat.Prime 3) (by decide),
      U_prime (by decide : Nat.Prime 23), U_prime (by decide : Nat.Prime 31),
      U_prime (by decide : Nat.Prime 61), U_prime (by decide : Nat.Prime 137),
      U_prime (by norm_num : Nat.Prime 547)]
  decide

/-- Replace a simple factor 7 by the components 25, 49 and 13. -/
theorem simple_seven {m : ℕ} (left : Nat.Coprime 7 m) (right : Nat.Coprime (5^2*7^2*13) m) :
    IsUnitaryPerfect (7*m) ↔ IsUnitaryPerfect ((5^2*7^2*13)*m) := by
  apply exchange (by decide) (by decide) left right
  rw [U_mul (a:=5^2*7^2) (b:=13) (by decide) (by decide) (by decide),
      U_mul (a:=5^2) (b:=7^2) (by decide) (by decide) (by decide),
      U_pp (by decide : Nat.Prime 5) (by decide), U_pp (by decide : Nat.Prime 7) (by decide),
      U_prime (by decide : Nat.Prime 13), U_prime (by decide : Nat.Prime 7)]
  decide

/-- This smaller exchange accounts for the examples 6 and 90. -/
theorem simple_three {m : ℕ} (left : Nat.Coprime 3 m) (right : Nat.Coprime (3^2*5) m) :
    IsUnitaryPerfect (3*m) ↔ IsUnitaryPerfect ((3^2*5)*m) := by
  apply exchange (by decide) (by decide) left right
  rw [U_mul (a:=3^2) (b:=5) (by decide) (by decide) (by decide),
      U_pp (by decide : Nat.Prime 3) (by decide),
      U_prime (by decide : Nat.Prime 5), U_prime (by decide : Nat.Prime 3)]
  decide

end Erdos1052.FriendlyBlocks
