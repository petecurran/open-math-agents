import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos1052.SquarefreeSeedBudget

/-- Every squarefree divisor has an odd number of proper divisors, except
at 1 which is the initial cyclotomic factor 3. -/
theorem proper_factor_residue (m : ℕ) (x : ZMod 8)
    (h : (3 : ZMod 8)^(2*m+1)*x = 1) : x = 3 := by
  have square : (3 : ZMod 8)^2 = 1 := by decide
  rw [pow_succ, pow_mul, square, one_pow, one_mul] at h
  have id : (3 : ZMod 8)*3=1 := by decide
  calc
    x = (3*3)*x := by rw [id, one_mul]
    _ = 3*(3*x) := mul_assoc _ _ _
    _ = 3 := by rw [h, mul_one]

/-- A positive odd exponent at a prime equal to 19 modulo 24
supplies a shifted odd part equal to two modulo three. -/
theorem odd_component_residue (q : ℕ) (hq : q % 24 = 19) (j : ℕ) :
    (q^(2*j+1) + 1) % 24 = 20 := by
  have hq' : (q : ZMod 24) = 19 := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show q ≡ 19 [MOD 24] from hq)
  have sqr : (19 : ZMod 24)^2=1 := by decide
  have h : (q^(2*j+1)+1 : ℕ) ≡ 20 [MOD 24] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [hq', pow_succ, pow_mul, sqr, one_pow, one_mul]
    decide
  exact h

/-- Count the two disjoint kinds of 2 modulo 3 factors, replace parity
remainders by the ternary budget, and round down to pairs. -/
theorem pair_budget {w b seed left direct shifted evenLeft evenShift oddLeft : ℕ}
    (layers : 2^(w+1) ≤ seed + direct + shifted + 2*evenShift)
    (disjoint : direct + shifted ≤ left)
    (split : left = 2*evenLeft + oddLeft)
    (ternary : seed + oddLeft ≤ b) :
    2^w ≤ b/2 + evenLeft + evenShift := by
  rw [pow_succ] at layers
  omega

end Erdos1052.SquarefreeSeedBudget

#print axioms Erdos1052.SquarefreeSeedBudget.proper_factor_residue
#print axioms Erdos1052.SquarefreeSeedBudget.odd_component_residue
#print axioms Erdos1052.SquarefreeSeedBudget.pair_budget
