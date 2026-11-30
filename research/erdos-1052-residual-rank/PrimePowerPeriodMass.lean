import PrimePowerPeriodRows
import PrimePowerPeriodTail

/-! An explicit upper bound on the abundancy available from all odd primes
whose orders divide twice a power of a common prime. -/
namespace Erdos1052.PrimePowerPeriodMass
open Finset PrimePowerPeriodTail PrimePowerPeriodHead

def factor (p : ℕ) : ℚ := 1+(p:ℚ)⁻¹
def value (S : Finset ℕ) := ∏ p ∈ S,factor p

theorem value_mono {S T : Finset ℕ} (sub : S ⊆ T) : value S ≤ value T :=
  prod_le_prod_of_subset_of_one_le sub (fun _ _ => by dsimp [factor]; positivity)
    (fun p _ _ => by dsimp [factor]; exact le_add_of_nonneg_right (by positivity))

theorem product_cost (S : Finset ℕ) (f : ℕ → ℚ) (nonneg : ∀ p, 0 ≤ f p) :
    (1-∑ p ∈ S,f p)*(∏ p ∈ S, (1+f p)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S fresh ih =>
    have cost := nonneg p
    have mass : 0 ≤ ∑ q ∈ S,f q := sum_nonneg (fun q _ => nonneg q)
    have positive : 0 ≤ ∏ q ∈ S,(1+f q) := prod_nonneg (fun q _ => by linarith [nonneg q])
    have loss := mul_nonneg (mul_nonneg cost (add_nonneg cost mass)) positive
    rw [sum_insert fresh,prod_insert fresh]
    nlinarith only [ih,loss]

private theorem combine (S : Finset ℕ) (pred : ℕ → Prop) [DecidablePred pred] {H D U : ℚ}
    (first : value (S.filter pred) ≤ H)
    (extra : (∑ p ∈ S.filter (fun p => ¬ pred p),(p:ℚ)⁻¹) ≤ D)
    (dp : D < 1) (short : H < U*(1-D)) : value S < U := by
  let A := S.filter pred
  let B := S.filter (fun p => ¬pred p)
  have nn (T : Finset ℕ) : 0 ≤ value T := prod_nonneg (fun _ _ => by dsimp [factor]; positivity)
  have charge : (1-D)*value B ≤ 1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left extra 1) (nn B)).trans
      (product_cost B (fun p => (p:ℚ)⁻¹) (fun _ => by positivity))
  have split : value A * value B = value S := prod_filter_mul_prod_filter_not S pred factor
  have total : value S*(1-D) ≤ H := calc
    _ = value A*((1-D)*value B) := by rw [←split]; ring
    _ ≤ value A*1 := mul_le_mul_of_nonneg_left charge (nn A)
    _ ≤ H := by simpa using first
  exact (mul_lt_mul_iff_left₀ (sub_pos.mpr dp)).mp (total.trans_lt short)

private theorem high_head {d : ℕ} (dp : 0 < d) (S : Finset ℕ)
    (primes : ∀ q ∈ S, q.Prime ∧ 2^17 ≤ q ∧ q ∣ 2^(2*d)-1) :
    (∑ q ∈ S,(q:ℚ)⁻¹) ≤ 2*(d:ℚ)/(17*131072) := by
  have pos : 0 < (2^(2*d)-1 : ℕ) := by have := Nat.one_lt_two_pow (by omega : 2*d ≠ 0); omega
  have sub : S ⊆ (2^(2*d)-1:ℕ).primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(primes q hq).1,(primes q hq).2.2,pos.ne'⟩
  have lower := pow_card_le_prod S id (2^17) (fun q hq => (primes q hq).2.1)
  have dvd := (prod_dvd_prod_of_subset S _ id sub).trans (Nat.prod_primeFactors_dvd (2^(2*d)-1))
  have card : 17*S.card ≤ 2*d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact lower.trans ((Nat.le_of_dvd pos dvd).trans (Nat.sub_le ..))
  calc
    _ ≤ ∑ _q ∈ S,(131072:ℚ)⁻¹ := sum_le_sum (fun q hq =>
      inv_anti₀ (by norm_num) (by exact_mod_cast (primes q hq).2.1))
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have cast : 17*(S.card:ℚ) ≤ 2*(d:ℚ) := by exact_mod_cast card
      linarith

private theorem params : ∀ b ∈ range 32, b.Prime → ∃ r ∈ rows, ∃ J ∈ range 13,
    r.1 = b ∧ r.2.1=b^J ∧ 4096 ≤ b^(J+1) := by decide +kernel

theorem upper {b : ℕ} (bp : b.Prime) (t : ℕ) (S : Finset ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ fits b t p) : value S < cap b := by
  classical
  by_cases big : 32 ≤ b
  · let pred := fits b 0
    have sub : S.filter pred ⊆ {3} := by
      intro q hq
      obtain ⟨mem,valid⟩ := mem_filter.mp hq
      have dvd := (PrimePowerPeriodLayer.order_test _ q).mp valid
      have exact3 : q ∣ 3 := by simpa using dvd
      exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq (primes q mem).1 (by decide)).mp exact3)
    apply combine S pred (H:=4/3) (D:=111/961)
    · exact (value_mono sub).trans (by norm_num [value,factor])
    · apply large_tail bp big t
      intro p hp
      obtain ⟨mem,no⟩ := mem_filter.mp hp
      exact ⟨(primes p mem).1,(primes p mem).2.1,(primes p mem).2.2,no⟩
    · norm_num
    · norm_num [cap,show b≠2 by omega,show b≠3 by omega]
  · obtain ⟨r,mem,J,_,rb,rd,start⟩ := params b (mem_range.mpr (lt_of_not_ge big)) bp
    let pred := fun q => fits b J q ∧ q < 2^17
    let R := S.filter (fun q => ¬pred q)
    have row := certified r mem
    have sub : S.filter pred ⊆ r.2.2.toFinset := by
      intro q hq
      obtain ⟨original,valid,small⟩ := mem_filter.mp hq
      exact List.mem_toFinset.mpr (row.1 q small (primes q original).1
        (rd ▸ (PrimePowerPeriodLayer.order_test _ q).mp valid))
    apply combine S pred (H:=partialProduct r) (D:=correction r.2.1)
    · simpa only [value,factor,partialProduct,one_div] using value_mono sub
    · have upperHead := high_head (d:=b^J) (pow_pos bp.pos J) (R.filter (fits b J)) (by
        intro q hq
        obtain ⟨inR,valid⟩ := mem_filter.mp hq
        obtain ⟨original,missing⟩ := mem_filter.mp inR
        have large : 2^17 ≤ q := by
          by_contra! small
          exact missing ⟨valid,small⟩
        exact ⟨(primes q original).1,large,(PrimePowerPeriodLayer.order_test _ q).mp valid⟩)
      have upperTail := small_tail bp start t (R.filter (fun q => ¬fits b J q)) (by
        intro q hq
        obtain ⟨inR,no⟩ := mem_filter.mp hq
        have orig := (mem_filter.mp inR).1
        exact ⟨(primes q orig).1,(primes q orig).2.1,grows (by omega) (primes q orig).2.2,no⟩)
      have split := sum_filter_add_sum_filter_not R (fits b J) (fun q => (q:ℚ)⁻¹)
      change (∑ q ∈ R,(q:ℚ)⁻¹) ≤ _
      rw [←split,correction,rd]
      exact (add_le_add upperHead upperTail).trans_eq (add_comm ..)
    · have bounds : ∀ r ∈ rows, correction r.2.1 < 1 := by decide +kernel
      exact bounds r mem
    · simpa [rb] using row.2

#print axioms upper
end Erdos1052.PrimePowerPeriodMass
