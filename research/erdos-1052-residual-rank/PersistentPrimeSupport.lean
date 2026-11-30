import Mathlib.Tactic

namespace Erdos1052.PersistentPrimeSupport

/-- The exact denominator of a partial abundance product bounds its gap. -/
theorem log_gap {P D : ℕ} (d : 0 < D) (low : P < 2*D) (p : 0 < P) :
    (1 : ℝ)/(2*D) ≤ Real.log ((2*D : ℝ)/P) := by
  have posD : (0 : ℝ) < D := by exact_mod_cast d
  have posP : (0 : ℝ) < P := by exact_mod_cast p
  have slack : (P : ℝ)+1 ≤ 2*D := by exact_mod_cast (show P+1 ≤ 2*D by omega)
  have z := Real.log_le_sub_one_of_pos (div_pos posP (by positivity : (0:ℝ)<2*D))
  rw [Real.log_div posP.ne' (by positivity : (2*(D:ℝ))≠0)] at z
  rw [Real.log_div (by positivity) posP.ne']
  have u : (1 : ℝ)/(2*D) ≤ 1-P/(2*D) := by
    field_simp
    linarith
  linarith

/-- When later components fill a definite gap the next denominator is small. -/
theorem next_component {j D x : ℝ} (d : 0 < D) (hx : 0 < x)
    (tail : 1/(4*D) ≤ j/x) : x ≤ 4*j*D := by
  have z := (div_le_div_iff₀ (by positivity : 0<4*D) hx).mp tail
  linarith

/-- Inside a prime path avoiding 0 and -1 modulo five, the three
allowed residues move only in the indicated directions. -/
theorem transitions (y q m : Fin 5) (source : y≠0 ∧ y≠4)
    (target : q≠0 ∧ q≠4) (odd_jump : m=2 ∨ m=3) (step : q+1=m*y) :
    (y=1 ∧ q=1 ∧ m=2) ∨ (y=1 ∧ q=2 ∧ m=3) ∨
    (y=2 ∧ q=3 ∧ m=2) ∨ (y=3 ∧ q=3 ∧ m=3) := by
  revert source target odd_jump step
  fin_cases y <;> fin_cases q <;> fin_cases m <;> decide

end Erdos1052.PersistentPrimeSupport

#print axioms Erdos1052.PersistentPrimeSupport.log_gap
#print axioms Erdos1052.PersistentPrimeSupport.next_component
#print axioms Erdos1052.PersistentPrimeSupport.transitions
