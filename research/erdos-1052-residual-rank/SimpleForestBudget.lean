import Mathlib.Tactic

namespace Erdos1052.SimpleForestBudget

/-- One binary digit, including the case when it creates a new prime. -/
def appendBit (x : ℕ) (b : Bool) := if b then 2*x else 2*x-1

theorem word_growth (w : List Bool) {x : ℕ} (hx : 1 ≤ x) :
    2^w.length*(x-1)+1 ≤ w.foldl appendBit x := by
  induction w generalizing x with
  | nil => simp; omega
  | cons b rest ih =>
    have pos : 1 ≤ appendBit x b := by cases b <;> simp [appendBit] <;> omega
    have step : 2*(x-1) ≤ appendBit x b - 1 := by
      cases b <;> simp [appendBit] <;> omega
    have bound := Nat.mul_le_mul_left (2^rest.length) step
    have tail := ih pos
    simp only [List.length_cons, List.foldl_cons, pow_succ]
    rw [Nat.mul_assoc]
    omega

/-- Nonlinear branch and arbitrary-core contributions preserve a small
upper bound, after uninterrupted one-child paths have been summed. -/
theorem height_gate {t h leaf spent branch : ℝ}
    (ht : 0 ≤ t) (old : t ≤ h) (half : h ≤ 1/2)
    (hl : leaf ≤ h/4) (hd : spent ≤ h/8)
    (hb : 0 ≤ branch) (bh : branch*h ≤ 1/8) :
    leaf+(spent+branch*t^2)/(1-t) ≤ h := by
  have h0 := ht.trans old
  have bt := (mul_le_mul_of_nonneg_left old hb).trans bh
  have bt2 := mul_le_mul_of_nonneg_right bt ht
  have den : 0 < 1-t := by linarith
  have ratio : (spent+branch*t^2)/(1-t) ≤ h/2 := by
    apply (div_le_iff₀ den).mpr
    nlinarith [mul_nonneg h0 (show 0 ≤ 1/2-t by linarith)]
  linarith

end Erdos1052.SimpleForestBudget

#print axioms Erdos1052.SimpleForestBudget.word_growth
#print axioms Erdos1052.SimpleForestBudget.height_gate
