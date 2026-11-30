import Mathlib.Tactic

namespace Erdos1052.TrilayerObstruction

/-- In every nonzero residue class of C, some one of the ten consecutive
exponents makes 1+2^i C divisible by 11. -/
theorem eleven_cover : ∀ c : ZMod 11, c ≠ 0 →
    ∃ i : Fin 10, 1 + 2^(i.val+1)*c = 0 := by decide

/-- If a is not a multiple of ten, its power of two is different from one. -/
theorem order_ten (a : ℕ) (h : a % 10 ≠ 0) : (2 : ZMod 11)^a ≠ 1 := by
  have periodic : (2 : ZMod 11)^10=1 := by decide
  have small : ∀ i : Fin 10, i ≠ 0 → (2 : ZMod 11)^i.val ≠ 1 := by decide
  have rep := Nat.mod_add_div a 10
  have red : (2 : ZMod 11)^a = 2^(a%10) := by
    conv_lhs => rw [←rep, pow_add, pow_mul, periodic, one_pow, mul_one]
  rw [red]
  apply small ⟨a%10,Nat.mod_lt _ (by decide)⟩
  intro hz
  exact h (congrArg Fin.val hz)

/-- Factorization of the prospective root at a multiple of five. -/
theorem fifth_factor (x : ℤ) :
    (x^5)^2-x^5+1=(x^2-x+1)*(x^8+x^7-x^5-x^4-x^3+x+1) := by ring

/-- Both factors in the preceding integer identity are proper. -/
theorem fifth_proper {x : ℤ} (h : 2 ≤ x) :
    1 < x^2-x+1 ∧ x^2-x+1 < (x^5)^2-x^5+1 := by
  have sq := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)
  have t : 2 ≤ x^2 := by nlinarith
  have x5 : x+1 ≤ x^5 := by
    have := mul_le_mul_of_nonneg_left t (show 0 ≤ x by omega)
    have u : x+1 ≤ x^3 := by nlinarith
    calc x+1 ≤ x^3 := u
         _ ≤ x^3*x^2 := le_mul_of_one_le_right (by positivity) (by omega)
         _ = x^5 := by ring
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ x^5-x-1 by omega) (show 0 ≤ x^5+x by positivity)]

/-- The bottom power at the sixth exponent already forces a composite term. -/
theorem six_composite : 1+2^2*(2^6-1 : ℕ)=11*23 := by decide

/-- The small possibilities for the prime chain, independent of any UPN search. -/
theorem small_chains : ∀ a : Fin 10, 0 < a.val →
    (∀ i : Fin 10, 1 ≤ i.val → i.val ≤ a.val →
       Nat.Prime (1 + 2^i.val * (2^a.val-1))) → a.val=1 ∨ a.val=2 := by
  intro a pos chain
  fin_cases a
  · exact False.elim ((by decide : ¬0<0) pos)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim ((by norm_num : ¬ Nat.Prime 15) (chain 1 (by decide) (by decide)))
  · exact False.elim ((by norm_num : ¬ Nat.Prime 121) (chain 3 (by decide) (by decide)))
  · exact False.elim ((by norm_num : ¬ Nat.Prime 63) (chain 1 (by decide) (by decide)))
  · exact False.elim ((by norm_num : ¬ Nat.Prime 253) (chain 2 (by decide) (by decide)))
  · exact False.elim ((by norm_num : ¬ Nat.Prime 255) (chain 1 (by decide) (by decide)))
  · exact False.elim ((by norm_num : ¬ Nat.Prime 511) (chain 1 (by decide) (by decide)))
  · exact False.elim ((by norm_num : ¬ Nat.Prime 1023) (chain 1 (by decide) (by decide)))

end Erdos1052.TrilayerObstruction

#print axioms Erdos1052.TrilayerObstruction.eleven_cover
#print axioms Erdos1052.TrilayerObstruction.order_ten
#print axioms Erdos1052.TrilayerObstruction.fifth_factor
#print axioms Erdos1052.TrilayerObstruction.fifth_proper
#print axioms Erdos1052.TrilayerObstruction.small_chains
