import Mathlib.Tactic

namespace Erdos1052.SquarePathSpacing

/-- A strict ceiling shift between two perfect powers, when the shift itself
is a power of the same degree. -/
theorem power_gap {m u v c d : ℕ} (hc : 0 < c)
    (small : c < m^(d+1)) (eqn : m^(d+1)*v^(d+1) = u^(d+1)+c) :
    v^d < m := by
  have eqn' : (m*v)^(d+1) = u^(d+1)+c := by simpa [mul_pow] using eqn
  have less : u < m*v := by
    by_contra! rev
    have := Nat.pow_le_pow_left rev (d+1)
    omega
  have up := Nat.pow_le_pow_left less.le d
  have hgap := Nat.mul_le_mul_right u up
  have hpos := Nat.mul_le_mul_left ((m*v)^d) (show u+1 ≤ m*v by omega)
  have key : (m*v)^d ≤ c := by
    rw [pow_succ (m*v), pow_succ u] at eqn'
    nlinarith only [hgap,hpos,eqn']
  have lt : m^d*v^d < m^d*m := by
    rw [← mul_pow, ← pow_succ]
    exact key.trans_lt small
  exact Nat.lt_of_mul_lt_mul_left lt

/-- A higher exact power must be at least the lower component raised to
the entire common degree. -/
theorem component_growth {m u v c d : ℕ} (hc : 0 < c)
    (small : c < m^(d+1)) (eqn : m^(d+1)*v^(d+1) = u^(d+1)+c) :
    v^(d+1) ≤ u := by
  have bound := power_gap hc small eqn
  have scaled := Nat.pow_le_pow_left bound.le (d+1)
  rw [← pow_mul, Nat.mul_comm d (d+1), pow_mul] at scaled
  by_contra! bad
  have up := Nat.pow_le_pow_left bad.le d
  have first := Nat.mul_le_mul_right u (up.trans scaled)
  have last := Nat.mul_le_mul_left (m^(d+1)) (show u+1 ≤ v^(d+1) by omega)
  rw [pow_succ u] at eqn
  nlinarith only [first,last,eqn,small]

end Erdos1052.SquarePathSpacing

#print axioms Erdos1052.SquarePathSpacing.power_gap
#print axioms Erdos1052.SquarePathSpacing.component_growth
