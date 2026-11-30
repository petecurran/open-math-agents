import PrimePowerPeriodTail

/-! Reciprocal mass away from the base level tends uniformly to zero as
the prime defining a tower grows. Its height is unrestricted. -/
namespace Erdos1052.PrimePowerPeriodDecay
open Finset PrimePowerPeriodLayer PrimePowerPeriodTail

theorem tail {b M : ℕ} (bp : b.Prime) (start : 2^M ≤ b)
    (N : ℕ) (S : Finset ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ fits b N p ∧ ¬ fits b 0 p) :
    (∑ p ∈ S, (p:ℚ)⁻¹) ≤ (M+3:ℚ)/2^M := by
  have scale (k : ℕ) : 2^(M+1+k) ≤ 2*b^(0+k+1) := by
    rw [pow_add,pow_succ,zero_add,pow_succ]
    have cmp := Nat.mul_le_mul start (Nat.pow_le_pow_left bp.two_le k)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 2 cmp
  have bound := layer_sum (J:=0) bp (fun k => M+1+k) scale N S (by simpa using primes)
  apply bound.trans
  have same (i : ℕ) : (((M+1+i:ℕ):ℚ)+1)/2^(M+1+i) =
      (((M:ℚ)+2)/2^(M+1)+(1/2^(M+1):ℚ)*i)/2^i := by
    push_cast; rw [pow_add (2:ℚ) (M+1) i]; ring
  simp only [same]
  apply (weighted_geometric (A:=((M:ℚ)+2)/2^(M+1)) (B:=1/2^(M+1)) (r:=2)
    (by positivity) (by positivity) (by norm_num) N).trans
  rw [pow_succ]
  norm_num
  ring_nf
  linarith

theorem uniform {η : ℚ} (pos : 0 < η) : ∃ B : ℕ, ∀ {b : ℕ}, b.Prime → B ≤ b →
    ∀ (N : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ fits b N p ∧ ¬ fits b 0 p) →
    (∑ p ∈ S, (p:ℚ)⁻¹) < η := by
  obtain ⟨t,large⟩ := exists_nat_gt (5/η)
  refine ⟨2^(t+t),?_⟩
  intro b bp big N S primes
  apply (tail bp big N S primes).trans_lt
  have tbound : (t:ℚ) < 2^t := by exact_mod_cast (Nat.lt_two_pow_self : t < 2^t)
  have one : (1:ℚ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have target : 5 < η*(2:ℚ)^t := by
    have lt := (div_lt_iff₀ pos).mp large
    linarith [mul_lt_mul_of_pos_left tbound pos]
  rw [pow_add,div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith only [tbound,one,mul_lt_mul_of_pos_right target (by positivity : 0<(2:ℚ)^t)]

#print axioms uniform
end Erdos1052.PrimePowerPeriodDecay
