import PrimePowerPeriodLayer

/-! Uniform tail bounds after an arbitrary initial prime-power period,
with the same constants used by the finite head certificates. -/
namespace Erdos1052.PrimePowerPeriodTail
open Finset PrimePowerPeriodLayer

def fits (b j p : ℕ) : Prop := orderOf (2 : ZMod p) ∣ 2*b^j

theorem grows {b i j p : ℕ} (le : i ≤ j) (valid : fits b i p) : fits b j p :=
  valid.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow b le))

theorem layer_sum {b J : ℕ} (bp : b.Prime) (u : ℕ → ℕ)
    (scale : ∀ k, 2^(u k) ≤ 2*b^(J+k+1)) (N : ℕ) (S : Finset ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ fits b (J+N) p ∧ ¬ fits b J p) :
    (∑ p ∈ S, (p:ℚ)⁻¹) ≤ ∑ k ∈ range N, (u k+1:ℚ)/2^(u k) := by
  classical
  induction N generalizing S with
  | zero =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
      (primes p hp).2.2.2 (by simpa using (primes p hp).2.2.1))
    simp [empty]
  | succ N ih =>
    let old := fun p => fits b (J+N) p
    let A := S.filter old
    let B := S.filter (fun p => ¬old p)
    have first := ih A (fun p hp => by
      obtain ⟨mem,valid⟩ := mem_filter.mp hp
      exact ⟨(primes p mem).1,(primes p mem).2.1,valid,(primes p mem).2.2.2⟩)
    have last := layer (scale N) B (by
      intro p hp
      obtain ⟨mem,early⟩ := mem_filter.mp hp
      obtain ⟨pp,odd,now,_⟩ := primes p mem
      have cur : orderOf (2 : ZMod p) ∣ 2*b^(J+N+1) := now
      exact ⟨pp,(order_test _ _).mp cur,modulus bp pp odd cur early⟩)
    rw [sum_range_succ]
    exact (sum_filter_add_sum_filter_not S old (fun p => (p:ℚ)⁻¹)).symm.le.trans
      (add_le_add first last)

theorem small_tail {b J : ℕ} (bp : b.Prime) (start : 4096 ≤ b^(J+1))
    (N : ℕ) (S : Finset ℕ) (primes : ∀ p ∈ S,
      p.Prime ∧ p ≠ 2 ∧ fits b (J+N) p ∧ ¬ fits b J p) :
    (∑ p ∈ S, (p:ℚ)⁻¹) ≤ 15/4096 := by
  have scale (k : ℕ) : 2^(13+k) ≤ 2*b^(J+k+1) := by
    rw [show J+k+1=J+1+k by omega,pow_add b, pow_add 2]
    have cmp := Nat.mul_le_mul start (Nat.pow_le_pow_left bp.two_le k)
    calc
      _ = 2*(4096*2^k) := by ring
      _ ≤ 2*(b^(J+1)*b^k) := Nat.mul_le_mul_left _ cmp
  have bound := layer_sum bp (fun k => 13+k) scale N S primes
  apply bound.trans
  have same : ∀ i : ℕ, (((13+i:ℕ):ℚ)+1)/2^(13+i) =
      ((14/8192:ℚ)+(1/8192:ℚ)*i)/2^i := by
    intro i; push_cast; rw [pow_add]; norm_num; ring
  simp only [same]
  exact (weighted_geometric (A := 14/8192) (B := 1/8192) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) N).trans (by norm_num)

theorem large_tail {b : ℕ} (bp : b.Prime) (big : 32 ≤ b) (N : ℕ) (S : Finset ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ fits b N p ∧ ¬ fits b 0 p) :
    (∑ p ∈ S, (p:ℚ)⁻¹) ≤ 111/961 := by
  have scale (k : ℕ) : 2^(1+5*(k+1)) ≤ 2*b^(0+k+1) := by
    rw [pow_add,pow_mul]; simpa using Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left big (k+1))
  have bound := layer_sum (J:=0) bp (fun k => 1+5*(k+1)) scale N S (by simpa using primes)
  apply bound.trans
  have same : ∀ i : ℕ, (((1+5*(i+1):ℕ):ℚ)+1)/2^(1+5*(i+1)) =
      ((7/64:ℚ)+(5/64:ℚ)*i)/32^i := by
    intro i; push_cast; rw [pow_add,pow_mul,pow_succ]; norm_num; ring
  simp only [same]
  exact (weighted_geometric (A := 7/64) (B := 5/64) (r := 32)
    (by norm_num) (by norm_num) (by norm_num) N).trans (by norm_num)

#print axioms small_tail
#print axioms large_tail
end Erdos1052.PrimePowerPeriodTail
