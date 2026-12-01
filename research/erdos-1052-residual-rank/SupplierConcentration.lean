import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Exact ingredients for the odd abundance gap and the shared-prime leaf estimate. -/

namespace Erdos1052.SupplierConcentration

theorem finite_odd_gap (s : Finset ℕ) (ho : ∀ x ∈ s, Odd x) (hx : ∀ x ∈ s, 1 < x) :
    (∏ x ∈ s, (x+1)) ≠ 2 * ∏ x ∈ s, x := by
  intro eqn
  by_cases h : s.card ≤ 1
  · by_cases empty : s = ∅
    · simp [empty] at eqn
    · have card : s.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        omega
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp card
      have gt := hx x (Finset.mem_singleton_self x)
      simp at eqn
      omega
  · have unit : ∀ x ∈ s, 2 ∣ x+1 := by
      intro x hm
      obtain ⟨k,hk⟩ := ho x hm
      exact ⟨k+1,by omega⟩
    have all : 2^s.card ∣ ∏ x ∈ s, (x+1) := by
      simpa using (Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun x : ℕ => x+1) unit)
    have multiple : (2:ℕ)^2 ∣ 2 * ∏ x ∈ s, x := by
      rw [←eqn]
      exact (pow_dvd_pow 2 (show 2 ≤ s.card by omega)).trans all
    have div : 2 ∣ ∏ x ∈ s, x := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      (show 2*2 ∣ 2*∏ x ∈ s, x by simpa [pow_two] using multiple)
    obtain ⟨x,hm,even⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp div
    exact (ho x hm).not_two_dvd_nat even

theorem leaf_margin {u h : ℚ} (hu : 1 ≤ u) (hh : 0 ≤ h) (hlt : h < 1) :
    2*h/(1-h) ≤ 2*u*(1/(1-h)-1) := by
  have pos : 0 < 1-h := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hh]

theorem high_cost_count {ι : Type*} (s : Finset ι) (cost : ι → ℕ) (u : ℕ) :
    u * (s.filter (fun i => u ≤ cost i)).card ≤ ∑ i ∈ s, cost i := by
  classical
  let h := s.filter (fun i => u ≤ cost i)
  have le : (∑ i ∈ h, u) ≤ ∑ i ∈ h, cost i :=
    Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
  calc
    u * h.card = ∑ i ∈ h, u := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ h, cost i := le
    _ ≤ ∑ i ∈ s, cost i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)

end Erdos1052.SupplierConcentration
#print axioms Erdos1052.SupplierConcentration.finite_odd_gap
#print axioms Erdos1052.SupplierConcentration.leaf_margin
#print axioms Erdos1052.SupplierConcentration.high_cost_count
