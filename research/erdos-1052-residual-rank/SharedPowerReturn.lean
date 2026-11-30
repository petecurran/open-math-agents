import SquareRegisterReturn

namespace Erdos1052.SharedPowerReturn

/-- A strict backward ceiling shift to another multiple of x cannot end
above the complementary factor z of the original value. -/
theorem le_complement {x z d shift c : ℕ} (xd : x ∣ d)
    (hc : 0 < c) (hc' : c < shift) (step : shift*d = x*z+c) : d ≤ z := by
  have all : x ∣ x*z+c := step ▸ dvd_mul_of_dvd_right xd _
  have xc : x ∣ c := (Nat.dvd_add_right (dvd_mul_right x z)).mp all
  have hs : x ≤ shift := (Nat.le_of_dvd hc xc).trans hc'.le
  by_contra! bad
  have h := Nat.mul_le_mul_left shift (show z+1 ≤ d by omega)
  have h' := Nat.mul_le_mul_right z hs
  nlinarith

/-- If the common power is at least its complementary factor, equality
is forced throughout and the shift is that common power plus one. -/
theorem tight_return {x z d shift c : ℕ} (hx : 2 ≤ x) (hd : 0 < d)
    (xd : x ∣ d) (hz : z ≤ x) (hc : 0 < c) (hc' : c < shift)
    (step : shift*d = x*z+c) : d = x ∧ z = x ∧ shift = x+1 := by
  have lo := Nat.le_of_dvd hd xd
  have hi := le_complement xd hc hc' step
  have dz : d = x := by omega
  have zz : z = x := by omega
  subst d
  subst z
  have xtotal : x ∣ x*x+c := step ▸ dvd_mul_of_dvd_right (dvd_refl x) _
  have xc := (Nat.dvd_add_right (dvd_mul_right x x)).mp xtotal
  exact ⟨rfl, rfl, SquareRegisterReturn.shift_eq_succ hx le_rfl xc hc hc' step⟩

end Erdos1052.SharedPowerReturn

#print axioms Erdos1052.SharedPowerReturn.le_complement
#print axioms Erdos1052.SharedPowerReturn.tight_return
