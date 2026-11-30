import PrimitiveSeedMass

/-! Count the prime factors of a binary seed using a configurable power
of two as a threshold, accounting exactly for its small prime divisors. -/
namespace Erdos1052.ScaledSeedCount
open Finset

def small (k : ℕ) : Finset ℕ := (Icc 3 (2^k-1)).filter Nat.Prime
def cost (k p : ℕ) := if p < 2^k then k-Nat.log 2 p else 0
def correction (k z : ℕ) := ∑ p ∈ (small k).filter (fun p => p ∣ 2^z+1), cost k p

theorem correction_le (k z : ℕ) :
    correction k z ≤ ∑ p∈small k,cost k p :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private theorem cost_bound (k : ℕ) {p : ℕ} (pp : p.Prime) : 2^k ≤ p*2^(cost k p) := by
  by_cases large : 2^k ≤ p
  · simpa [cost,not_lt.mpr large] using large
  have below : p < 2^k := by omega
  have loglt := (Nat.log_lt_iff_lt_pow (by decide : 1<2) pp.ne_zero).mpr below
  have scale := Nat.pow_log_le_self 2 pp.ne_zero
  rw [cost,if_pos below]
  calc
    2^k = 2^(Nat.log 2 p)*2^(k-Nat.log 2 p) := by
      rw [←pow_add]; congr 1; omega
    _ ≤ _ := Nat.mul_le_mul_right _ scale

theorem count (k z : ℕ) (zp : 0<z) : k*(2^z+1:ℕ).primeFactors.card ≤ z+correction k z := by
  classical
  let X := 2^z+1
  let S := X.primeFactors
  have odd (p : ℕ) (hp : p∈S) : p ≠ 2 := by
    intro eq
    subst p
    have dvd := Nat.dvd_of_mem_primeFactors hp
    have even : 2∣2^z := dvd_pow_self _ zp.ne'
    change 2∣2^z+1 at dvd
    omega
  let T := S.filter (fun p => p<(2^k))
  have sub : T ⊆ (small k).filter (fun p => p∣2^z+1) := by
    intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors mem
    have neq := odd p mem
    have two := pp.two_le
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pp⟩,Nat.dvd_of_mem_primeFactors mem⟩
  have compare : ∑ p ∈ S, cost k p ≤ correction k z := calc
    _ = ∑ p ∈ T,cost k p := by
      rw [show T=S.filter (fun p => p<(2^k)) from rfl,sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : p<(2^k) <;> simp [h,cost]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have total : 2^(k*S.card) ≤ X*2^(correction k z) := calc
    _ = ∏ _p ∈ S,(2^k) := by rw [pow_mul,prod_const]
    _ ≤ ∏ p ∈ S,(p*2^cost k p) := prod_le_prod' (fun p hp => cost_bound k (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ S,p)*2^(∑ p ∈ S,cost k p) := by rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.mul_le_mul (Nat.le_of_dvd (by dsimp [X]; positivity) (Nat.prod_primeFactors_dvd X))
      (Nat.pow_le_pow_right (by decide) compare)
  have gt := Nat.one_lt_two_pow zp.ne'
  have base : X < 2^(z+1) := by dsimp [X]; rw [pow_succ]; omega
  have high : 2^(k*S.card) < 2^(z+correction k z+1) := calc
    _ ≤ _ := total
    _ < 2^(z+1)*2^(correction k z) := Nat.mul_lt_mul_of_pos_right base (by positivity)
    _ = _ := by rw [←pow_add]; congr 1; omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp high)

#print axioms count
end Erdos1052.ScaledSeedCount
