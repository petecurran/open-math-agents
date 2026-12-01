import Mathlib.Tactic

namespace Erdos1052.NearbyBinaryTransfers

/-- Factor the seed at a binary exponent congruent to 2 modulo 4. -/
theorem two_mod_four_seed (x : ℤ) :
    4*x^4+1=(2*x^2-2*x+1)*(2*x^2+2*x+1) := by ring

theorem both_seed_factors_small {x : ℤ} (hx : 2 ≤ x) :
    1 < 2*x^2-2*x+1 ∧ 2*x^2-2*x+1 ≤ 2*x^2+2*x+1 ∧
    2*x^2+2*x+1 < 4*x^2 := by
  have hh := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- A transferred factor's abundance exactly replaces one binary step. -/
theorem peel_one {X : ℚ} (hx : 0<X) :
    (1+1/(2*X))*(1+1/(2*X+1))=1+1/X := by
  field_simp
  ring

theorem peel_two {X : ℚ} (hx : 0<X) :
    (1+1/(4*X))*(1+1/((4*X+1)/3))=1+1/X := by
  field_simp
  ring

/-- The coefficient and numerator offset along a chain give its next vertex. -/
theorem chain_step {y c s p q k : ℕ} (h : p*s=y+c) (child : p+1=k*q) :
    q*(s*k)=y+(c+s) := by
  calc
    _ = (k*q)*s := by ring
    _ = (p+1)*s := by rw [child]
    _ = y+(c+s) := by nlinarith

/-- Three distinct odd integers separated by two cannot all be primes above 3. -/
theorem three_odd_residues (n : ℕ) : 3 ∣ n ∨ 3 ∣ n+2 ∨ 3 ∣ n+4 := by omega

end Erdos1052.NearbyBinaryTransfers

#print axioms Erdos1052.NearbyBinaryTransfers.two_mod_four_seed
#print axioms Erdos1052.NearbyBinaryTransfers.both_seed_factors_small
#print axioms Erdos1052.NearbyBinaryTransfers.peel_one
#print axioms Erdos1052.NearbyBinaryTransfers.peel_two
#print axioms Erdos1052.NearbyBinaryTransfers.chain_step
#print axioms Erdos1052.NearbyBinaryTransfers.three_odd_residues
