import Mathlib.Tactic

namespace Erdos1052.FourSimpleSquares

private def singles : List ℕ := [3,5,7,13]
private def scale : ℕ := 10^12
private def cutoff : ℕ := 1000

private def factors (xs : List ℕ) : ℕ × ℕ :=
  (128 * (xs.map (fun p => p*p+1)).prod, 65 * (xs.map (fun p => p*p)).prod)

private def possiblePrime (p : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31].all (fun d => d == p || p%d != 0)

private def ceilDiv (n d : ℕ) := (n+d-1)/d

private def upperTest (xs : List ℕ) (a : ℕ) (restricted : Bool) : Bool := Id.run do
  let (num, den) := factors xs
  let mut mass := ceilDiv scale (2*cutoff^2)
  for p in List.range (cutoff+1) do
    if p > 2 && possiblePrime p && !(singles.contains p) && !(xs.contains p) then
      let q := p^3
      let bad := Nat.gcd (q+1) (3*5*7*13) != 1 || num*(q+1) >= 2*den*q
      let d := if restricted && bad then q*p else q
      mass := mass + ceilDiv scale d
  return mass < scale && num*(2^a+1)*scale < 2*den*2^a*(scale-mass)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem five_upper_bounds :
    upperTest [17,19,23,29] 12 false = true ∧
    upperTest [11,19,23,29] 12 false = true ∧
    upperTest [11,17,29,31] 12 false = true ∧
    upperTest [11,17,19,37] 16 false = true ∧
    upperTest [11,17,19,31] 20 true = true := by decide +kernel

theorem lower_bounds :
    let f := factors [11,17,19,29]
    let g := factors [11,17,19,31]
    f.1 > 2*f.2 ∧ g.1*(2^16+1) > 2*g.2*2^16 := by decide

/-- Replacing an allowed cube by an exact square has a strictly smaller
multiplicative effect at the next possible base. -/
theorem square_upgrade_step {p : ℕ} (hp : 2 ≤ p) :
    (p^3+p)*((p+1)^3+1) > ((p+1)^3+(p+1))*(p^3+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  nlinarith [Nat.zero_le (k^2), Nat.zero_le (k^3)]

end Erdos1052.FourSimpleSquares

#print axioms Erdos1052.FourSimpleSquares.five_upper_bounds
#print axioms Erdos1052.FourSimpleSquares.lower_bounds
#print axioms Erdos1052.FourSimpleSquares.square_upgrade_step
