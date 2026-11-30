import Mathlib.Tactic

namespace Erdos1052.SquareRegisterReturn

/-- An odd square can return under binary ceiling division to a multiple of its
base only at a shift one greater than that base. -/
theorem shift_eq_succ {p d shift c : ℕ} (hp : 2 ≤ p) (hd : p ≤ d)
    (multiple : p ∣ c) (hc : 0 < c) (hc' : c < shift)
    (shifted : shift*d = p*p+c) : shift = p+1 := by
  have hpc : p ≤ c := Nat.le_of_dvd hc multiple
  have hs : p < shift := by omega
  have hmul := Nat.mul_le_mul_left shift hd
  by_contra h
  have hgap : p+2 ≤ shift := by omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hgap
  rw [hb] at hmul hc'
  have nonneg : b ≤ b*p := by
    simpa using Nat.mul_le_mul_left b (show 1 ≤ p by omega)
  nlinarith

/-- If a power-of-two shift sends p² to a missing multiple of p, the base
must be one less than a power of two. -/
theorem mersenne_of_return {p d s c : ℕ} (hp : 2 ≤ p) (hd : 0 < d)
    (pd : p ∣ d) (hc : 0 < c) (hc' : c < 2^s)
    (shifted : 2^s*d = p*p+c) : p+1 = 2^s := by
  have divides_total : p ∣ p*p+c := shifted ▸ dvd_mul_of_dvd_right pd _
  have divides_c : p ∣ c := (Nat.dvd_add_right (dvd_mul_right p p)).mp divides_total
  exact (shift_eq_succ hp (Nat.le_of_dvd hd pd) divides_c hc hc' shifted).symm

end Erdos1052.SquareRegisterReturn

#print axioms Erdos1052.SquareRegisterReturn.shift_eq_succ
#print axioms Erdos1052.SquareRegisterReturn.mersenne_of_return
