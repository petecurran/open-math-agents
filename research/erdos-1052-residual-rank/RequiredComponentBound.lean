import Mathlib.Tactic

namespace Erdos1052.RequiredComponentBound

/-- In a strict rational comparison the uncancelled denominator controls the gap. -/
theorem rational_separation {A B D P : ℕ} (h : B * P < A * D) :
    1 / ((A : ℚ) * D) ≤ 1 - (B : ℚ) * P / ((A : ℚ) * D) := by
  have hn : B * P + 1 ≤ A * D := h
  have hz : 0 < A * D := lt_of_le_of_lt (Nat.zero_le _) h
  have pos : 0 < (A : ℚ) * D := by exact_mod_cast hz
  have sep : (B : ℚ) * P + 1 ≤ (A : ℚ) * D := by exact_mod_cast hn
  rw [le_sub_iff_add_le, ← add_div]
  apply (div_le_iff₀ pos).mpr
  linarith

/-- Passing to an earlier prefix increases the deficit by at most the
sum of the remaining reciprocal contributions. -/
theorem deficit_prefix {w z tail : ℚ} (hw : w ≤ 1) (hz : z ≤ 1)
    (ht : 1-z ≤ tail) : 1-w*z ≤ (1-w)+tail := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hz)]

/-- If the final deficit is less than half the rational separation, the
next optional component is bounded by the earlier denominator. -/
theorem next_optional {M x s g : ℚ} (hM : 0 < M) (hx : 0 < x)
    (h : 1/M ≤ g+s/x) (small : g < 1/(2*M)) : x ≤ 2*M*s := by
  have hs : g*M < 1/2 := by
    apply (lt_div_iff₀ (by norm_num : (0:ℚ) < 2)).mpr
    have h' := (lt_div_iff₀ (mul_pos (by norm_num) hM)).mp small
    linarith
  have hb := (div_le_iff₀ hM).mp h
  have hc := mul_le_mul_of_nonneg_right hb hx.le
  field_simp [hx.ne'] at hc
  nlinarith [mul_lt_mul_of_pos_right hs hx]

/-- A strict positive deficit after including the optional components
imposes a bound on some required component. -/
theorem compulsory_power {d u x : ℚ} (hd : 0 < d) (hx : 0 < x)
    (mass : d ≤ u/x) : x ≤ u/d := by
  apply (le_div_iff₀ hd).mpr
  simpa [mul_comm] using (le_div_iff₀ hx).mp mass

end Erdos1052.RequiredComponentBound

#print axioms Erdos1052.RequiredComponentBound.rational_separation
#print axioms Erdos1052.RequiredComponentBound.deficit_prefix
#print axioms Erdos1052.RequiredComponentBound.next_optional
#print axioms Erdos1052.RequiredComponentBound.compulsory_power
