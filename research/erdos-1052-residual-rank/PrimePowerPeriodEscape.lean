import PrimePowerPeriodMass
import OMAReductions.R_Erdos1052_erdos_1052_R2
import OMAReductions.R_Erdos1052_erdos_1052_R4

/-! Every unitary perfect number beyond the first three must receive a
definite amount of its abundancy from outside every prime-power period. -/
namespace Erdos1052.PrimePowerPeriodEscape
open Finset PrimePowerPeriodMass PrimePowerPeriodHead PrimePowerPeriodTail
open scoped Classical

def eligible (b p : ℕ) : Prop := ∃ t : ℕ, fits b t p
def oddFactors (n : ℕ) := n.primeFactors.erase 2
noncomputable def inside (n b : ℕ) := (oddFactors n).filter (fun p => eligible b p)
noncomputable def outside (n b : ℕ) := (oddFactors n).filter (fun p => ¬ eligible b p)
def component (n p : ℕ) := p ^ n.factorization p
def contribution (n p : ℕ) : ℚ := 1 + (component n p : ℚ)⁻¹

theorem small_cap (b : ℕ) : cap b < 7/4 := by unfold cap; split_ifs <;> norm_num

theorem fit_upper {b : ℕ} (bp : b.Prime) (S : Finset ℕ)
    (h : ∀ p ∈ S,p.Prime ∧ p ≠ 2 ∧ eligible b p) : value S < cap b := by
  classical
  let index := fun p => if yes : eligible b p then Classical.choose yes else 0
  apply upper bp (S.sup index) S
  intro p hp
  obtain ⟨pp,odd,yes⟩ := h p hp
  have w : fits b (index p) p := by
    simpa [index,yes] using Classical.choose_spec yes
  exact ⟨pp,odd,grows (le_sup hp) w⟩

theorem component_ge {n p : ℕ} (mem : p ∈ n.primeFactors) : p ≤ component n p := by
  have pp := Nat.prime_of_mem_primeFactors mem
  have ep : n.factorization p ≠ 0 := by apply Finsupp.mem_support_iff.mp; rwa [Nat.support_factorization]
  exact Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self _ ep)

theorem inside_bound (n : ℕ) {b : ℕ} (bp : b.Prime) :
    (∏ p ∈ inside n b,contribution n p) < cap b := by
  classical
  have props (p : ℕ) (hp : p ∈ inside n b) : p.Prime ∧ p ≠ 2 ∧ eligible b p := by
    obtain ⟨mem,yes⟩ := mem_filter.mp hp
    obtain ⟨odd,listed⟩ := mem_erase.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors listed,odd,yes⟩
  apply lt_of_le_of_lt _ (fit_upper bp _ props)
  apply prod_le_prod (fun p _ => by dsimp [contribution]; positivity)
  intro p hp
  change 1 + (component n p : ℚ)⁻¹ ≤ 1 + (p : ℚ)⁻¹
  apply add_le_add_right
  exact inv_anti₀ (by exact_mod_cast (props p hp).1.pos)
    (by exact_mod_cast component_ge (mem_erase.mp (mem_filter.mp hp).1).2)

theorem balance {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (ap : 0 < n.factorization 2) (b : ℕ) :
    contribution n 2 * ((∏ p ∈ inside n b,contribution n p)*(∏ p ∈ outside n b,contribution n p)) = 2 := by
  classical
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization up.2.ne').mpr ap,up.2.ne'⟩
  rw [show (∏ p ∈ inside n b,contribution n p)*(∏ p ∈ outside n b,contribution n p) =
      ∏ p ∈ n.primeFactors.erase 2,contribution n p from
      prod_filter_mul_prod_filter_not (oddFactors n) (eligible b) (contribution n),
    Finset.mul_prod_erase _ _ two]
  have exactProd := (OMA.R_Erdos1052_erdos_1052_R4.mem_good up (le_refl _)).1.2.2
  rw [prod_image (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n)] at exactProd
  simpa only [contribution,component,one_div] using exactProd

theorem binary_limit {n a : ℕ} (ha : a ≤ n.factorization 2) :
    contribution n 2 ≤ 1 + (2^a:ℚ)⁻¹ := by
  dsimp [contribution,component]
  push_cast
  apply add_le_add_right
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) ha)

theorem escape_mass {n b : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (beyond : ¬ (n=6 ∨ n=60 ∨ n=90)) :
    (25/256:ℚ) < ∑ p ∈ outside n b,(component n p : ℚ)⁻¹ := by
  have ap : 5 ≤ n.factorization 2 := by
    by_contra! small
    exact beyond (OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent up small)
  have binary : contribution n 2 ≤ 33/32 := by
    exact (binary_limit ap).trans (by norm_num)
  have inner := (inside_bound n bp).trans (small_cap b)
  let outer := ∏ p ∈ outside n b,contribution n p
  have op : 0 < outer := prod_pos (fun p _ => by dsimp [contribution]; positivity)
  have ip : 0 ≤ ∏ p ∈ inside n b,contribution n p := prod_nonneg (fun p _ => by dsimp [contribution]; positivity)
  by_contra! small
  have cost := product_cost (outside n b) (fun p => (component n p : ℚ)⁻¹) (fun _ => by positivity)
  change (1-∑ p ∈ outside n b,(component n p : ℚ)⁻¹)*outer ≤ 1 at cost
  have ex : outer ≤ 256/231 := by
    have lower := mul_le_mul_of_nonneg_right (sub_le_sub_left small 1) op.le
    linarith
  have impossibleBound : contribution n 2 * ((∏ p ∈ inside n b,contribution n p)*outer) <
      (33/32)*((7/4)*(256/231)) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right binary (mul_nonneg ip op.le))
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact (mul_lt_mul_of_pos_right inner op).trans_le (mul_le_mul_of_nonneg_left ex (by norm_num))
  rw [show contribution n 2 * ((∏ p ∈ inside n b,contribution n p)*outer) = 2 from
    balance up (by omega) b] at impossibleBound
  norm_num at impossibleBound

theorem none_implies_small {n b : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (all : ∀ p ∈ oddFactors n, eligible b p) : n=6 ∨ n=60 ∨ n=90 := by
  classical
  by_contra beyond
  have mass := escape_mass up bp beyond
  have empty : outside n b = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
    (mem_filter.mp hp).2 (all p (mem_filter.mp hp).1))
  rw [empty,sum_empty] at mass
  norm_num at mass

#print axioms escape_mass
#print axioms none_implies_small
end Erdos1052.PrimePowerPeriodEscape
