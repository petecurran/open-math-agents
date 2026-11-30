import Mathlib.Tactic

namespace Erdos1052.LeafPathGap

theorem no_first_leaf {X : ℚ} (h : 8 ≤ X) :
    32/(45*X) < (X-1)/X^2 := by
  have pos : 0<X := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]

theorem no_second_link {X : ℚ} (h : 64 ≤ X) :
    1/(2*X) + 2/(16*X-10) + 4/(3*(4*X-1)) < (X-1)/X^2 := by
  have pos : 0<X := by linarith
  have v : 0<16*X-10 := by linarith
  have z : 0<4*X-1 := by linarith
  have c : 2/(16*X-10) ≤ 13/(100*X) := by
    rw [div_le_div_iff₀ v (by positivity)]
    linarith
  have d : 4/(3*(4*X-1)) ≤ 17/(50*X) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc
    _ ≤ 1/(2*X)+13/(100*X)+17/(50*X) := by linarith
    _ = 97/(100*X) := by field_simp; ring
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]

theorem larger_parent_tail {p : ℚ} (h : 1<p) :
    2/(8*p-2) < 1/(2*p) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- D represents 2^j. The exact fork threshold needs only X at least 4D. -/
theorem broken_link {X D : ℚ} (hD : 1 ≤ D) (hX : 4*D ≤ X) :
    (1-7/(12*D))/(X-1) < (X-1)/X^2 := by
  have dp : 0<D := by linarith
  have xp : 0<X := by linarith
  have yp : 0<X-1 := by linarith
  have a : 2/X < 7/(12*D) := by
    rw [div_lt_div_iff₀ xp (by positivity)]
    linarith
  have b : (1-2/X)/(X-1) < (X-1)/X^2 := by
    rw [div_lt_div_iff₀ yp (by positivity)]
    field_simp
    nlinarith
  exact lt_trans ((div_lt_div_iff_of_pos_right yp).mpr (by linarith)) b

end Erdos1052.LeafPathGap

#print axioms Erdos1052.LeafPathGap.no_first_leaf
#print axioms Erdos1052.LeafPathGap.no_second_link
#print axioms Erdos1052.LeafPathGap.larger_parent_tail
#print axioms Erdos1052.LeafPathGap.broken_link
