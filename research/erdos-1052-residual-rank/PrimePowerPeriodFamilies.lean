import PrimePowerPeriodDecay
import OrderCover

/-! A bounded number of prime-power towers with sufficiently large bases
cannot supply any extra odd prime beyond a fixed number of exceptions. -/
namespace Erdos1052.PrimePowerPeriodFamilies
open Finset PrimePowerPeriodTail PrimePowerPeriodDecay OrderCover
open scoped Classical

/-- Height may depend on the tower and on the prime being covered. -/
theorem collapse (K J : ℕ) : ∃ B : ℕ, ∀ {n : ℕ}, IsUnitaryPerfect n →
    ∀ E A : Finset ℕ, E.card ≤ K → A.card ≤ J → (∀ b ∈ A,b.Prime ∧ B ≤ b) →
    (∀ p ∈ n.primeFactors,p ∈ insert 2 (insert 3 E) ∨ ∃ b ∈ A, ∃ t, fits b t p) →
    n.primeFactors ⊆ insert 2 (insert 3 E) := by
  classical
  obtain ⟨δ,dp,gap⟩ := reciprocal_mass_of_remaining (K+2)
  let η : ℚ := δ/(J+1)
  have ηp : 0 < η := div_pos dp (by positivity)
  obtain ⟨B,small⟩ := uniform ηp
  refine ⟨B,?_⟩
  intro n up E A ec ac large cover
  let U := insert 2 (insert 3 E)
  let S := n.primeFactors.filter (fun p => p ∈ U)
  let T := n.primeFactors.filter (fun p => p ∉ U)
  let w := fun p : ℕ => p ^ n.factorization p
  by_contra fail
  obtain ⟨p,pm,absent⟩ := Finset.not_subset.mp fail
  have nonempty : T.Nonempty := ⟨p,mem_filter.mpr ⟨pm,absent⟩⟩
  have sc : S.card ≤ K+2 := by
    have sub : S ⊆ U := fun _ hp => (mem_filter.mp hp).2
    have h2 := card_insert_le 2 (insert 3 E)
    have h3 := card_insert_le 3 E
    have := card_le_card sub
    dsimp [U] at this
    omega
  have base (q : ℕ) (hq : q ∈ S ∪ T) : q ∈ n.primeFactors :=
    (mem_union.mp hq).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  have pos (q : ℕ) (hq : q ∈ S ∪ T) : 0 < w q := pow_pos (Nat.prime_of_mem_primeFactors (base q hq)).pos _
  have bal := prod_filter_mul_prod_filter_not n.primeFactors (fun q => q ∈ U)
    (fun q => (w q:ℚ)/((w q:ℚ)+1))
  have lower := gap S T w sc nonempty pos (bal.trans (inverse_weight_balance up))
  have assign (q : ℕ) (hq : q ∈ T) : ∃ b ∈ A, ∃ t, fits b t q := by
    obtain ⟨mem,bad⟩ := mem_filter.mp hq
    exact (cover q mem).resolve_left bad
  choose! tower membership exponent good using assign
  let height := T.sup exponent
  have row (b : ℕ) (hb : b ∈ A) : (∑ q ∈ T.filter (fun q => tower q=b),(q:ℚ)⁻¹) ≤ η := by
    apply (small (large b hb).1 (large b hb).2 height _ _).le
    intro q hq
    obtain ⟨tm,eq⟩ := mem_filter.mp hq
    obtain ⟨mem,missing⟩ := mem_filter.mp tm
    have odd : q ≠ 2 := by intro e; exact missing (by simp [U,e])
    have not3 : q ≠ 3 := by intro e; exact missing (by simp [U,e])
    have qp := Nat.prime_of_mem_primeFactors mem
    refine ⟨qp,odd,eq ▸ grows (le_sup tm) (good q tm),?_⟩
    intro initial
    have div := (PrimePowerPeriodLayer.order_test _ q).mp initial
    exact not3 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 3)).mp (by simpa using div))
  have total := sum_le_sum row
  rw [sum_fiberwise_of_maps_to membership] at total
  have upperT : (∑ q ∈ T,1/((w q:ℚ)+1)) ≤ ∑ q ∈ T,(q:ℚ)⁻¹ := by
    apply sum_le_sum
    intro q hq
    have mem := (mem_filter.mp hq).1
    have qp := Nat.prime_of_mem_primeFactors mem
    have ep := qp.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have qw : q ≤ w q := by simpa [w] using Nat.pow_le_pow_right qp.pos (show 1 ≤ n.factorization q from ep)
    rw [←one_div]
    apply one_div_le_one_div_of_le (by exact_mod_cast qp.pos)
    exact_mod_cast (show q ≤ w q+1 by omega)
  have low := lower.trans (upperT.trans total)
  simp only [sum_const,nsmul_eq_mul] at low
  have cq : (A.card:ℚ) ≤ J := by exact_mod_cast ac
  have high := mul_le_mul_of_nonneg_right cq ηp.le
  have product : ((J:ℚ)+1)*η=δ := by dsimp [η]; field_simp
  nlinarith only [low,high,product,ηp]

#print axioms collapse
end Erdos1052.PrimePowerPeriodFamilies
