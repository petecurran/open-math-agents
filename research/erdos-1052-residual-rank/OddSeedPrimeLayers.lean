import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos1052.OddSeedPrimeLayers

/-- Removing one factor of two from the order at a fresh prime leaves
exactly the prime power indexing the layer. -/
theorem pure_order {r j u : ℕ} (hr : r.Prime)
    (last : 2*u ∣ 2*r^(j+1)) (fresh : ¬ 2*u ∣ 2*r^j) :
    2*u = 2*r^(j+1) := by
  have hu : u ∣ r^(j+1) := by
    obtain ⟨c,hc⟩ := last
    exact ⟨c, by nlinarith⟩
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hr).mp hu
  by_cases eq : i = j+1
  · rw [eq]
  · exfalso
    exact fresh (Nat.mul_dvd_mul_left 2 (pow_dvd_pow r (by omega : i ≤ j)))

/-- Each pair of successive terms of the alternating quotient contributes
two modulo three when the input is minus one. -/
def quotientPairs (x : ZMod 3) : ℕ → ZMod 3
  | 0 => 1
  | m+1 => x^2 * quotientPairs x m + (1-x)

theorem quotient_identity (x : ZMod 3) (m : ℕ) :
    (x+1)*quotientPairs x m = x^(2*m+1)+1 := by
  induction m with
  | zero => simp [quotientPairs]
  | succ m ih =>
    rw [quotientPairs, show 2*(m+1)+1 = (2*m+1)+2 by omega, pow_add]
    linear_combination x^2 * ih

theorem quotient_residue (m : ℕ) :
    quotientPairs (-1) m = (2*m+1 : ℕ) := by
  induction m with
  | zero => simp [quotientPairs]
  | succ m ih =>
    rw [quotientPairs, ih]
    push_cast
    ring

/-- Any prime whose seed valuation changes must enter the remaining exponent.
Iterating larger such primes in a finite prime set ends at an odd valuation. -/
theorem ascent {S : Finset ℕ} {good : ℕ → Prop} {p : ℕ} (hp : p ∈ S)
    (step : ∀ x ∈ S, ¬ good x → ∃ y ∈ S, x < y) :
    ∃ q ∈ S, p ≤ q ∧ good q := by
  classical
  let tail := S.filter (p ≤ ·)
  have inhabited : tail.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, le_rfl⟩⟩
  let q := tail.max' inhabited
  obtain ⟨hq,hpq⟩ := Finset.mem_filter.mp (tail.max'_mem inhabited)
  refine ⟨q,hq,hpq,?_⟩
  by_contra bad
  obtain ⟨y,hy,hlt⟩ := step q hq bad
  have member : y ∈ tail := Finset.mem_filter.mpr ⟨hy, hpq.trans hlt.le⟩
  exact (not_lt_of_ge (tail.le_max' y member)) hlt

end Erdos1052.OddSeedPrimeLayers

#print axioms Erdos1052.OddSeedPrimeLayers.pure_order
#print axioms Erdos1052.OddSeedPrimeLayers.quotient_identity
#print axioms Erdos1052.OddSeedPrimeLayers.quotient_residue
#print axioms Erdos1052.OddSeedPrimeLayers.ascent
