import SeedPrimeLift

namespace Erdos1052.TernarySupplierLayers

/-- The exact residual of a ternary layer has residue 3 modulo 8 and is
coprime to 3. -/
theorem layer {x : ℕ} (eight : 8 ∣ x) (three : x % 3 = 2) :
    ∃ w : ℕ, x^3+1 = (x+1)*(3*w) ∧ w%8 = 3 ∧ w%3 = 1 := by
  have form : x = 24*(x/24)+8 := by omega
  set t := x/24
  refine ⟨192*t^2+120*t+19, ?_, ?_, ?_⟩
  · change x = 24*t+8 at form
    rw [form]
    ring
  · omega
  · omega

/-- If all prime divisors fall in classes 1 and 3 modulo 8, a product in
class 3 contains a class-3 prime to odd valuation. -/
theorem odd_factor {w : ℕ} (positive : w ≠ 0) (res : (w : ZMod 8) = 3)
    (classes : ∀ p ∈ w.primeFactors, (p : ZMod 8) = 1 ∨ (p : ZMod 8) = 3) :
    ∃ p ∈ w.primeFactors, (p : ZMod 8) = 3 ∧ Odd (w.factorization p) := by
  have nontriv : (w : ZMod 8) ≠ 1 := by rw [res]; decide
  obtain ⟨p,hp,hpow⟩ := SeedPrimeLift.factor_residue positive nontriv
  rcases classes p hp with h | h
  · simp [h] at hpow
  · refine ⟨p,hp,h,?_⟩
    rcases Nat.even_or_odd (w.factorization p) with even | odd
    · obtain ⟨j,hj⟩ := even
      exfalso
      apply hpow
      rw [h,hj,← two_mul,pow_mul]
      rw [show (3 : ZMod 8)^2=1 by decide,one_pow]
    · exact odd

/-- The final counting estimate uses only these three integer inequalities. -/
theorem rank {b c r s : ℕ} (binary : b ≤ s+1+44*c) (suppliers : c ≤ r+34)
    (layers : s ≤ r+32) : b ≤ 45*r+1529 := by omega

end Erdos1052.TernarySupplierLayers

#print axioms Erdos1052.TernarySupplierLayers.layer
#print axioms Erdos1052.TernarySupplierLayers.odd_factor
#print axioms Erdos1052.TernarySupplierLayers.rank
