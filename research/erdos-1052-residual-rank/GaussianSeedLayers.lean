import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace Erdos1052.GaussianSeedLayers

def base : GaussianInt := ⟨1,1⟩

theorem norm_factor (z : GaussianInt) :
    (z-1).norm * (z+1).norm = (z^2-1).norm := by
  rw [← Zsqrtd.norm_mul, show (z-1)*(z+1)=z^2-1 by ring]

private theorem norm_dvd {z w : GaussianInt} (h : z ∣ w) : z.norm ∣ w.norm := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c.norm, Zsqrtd.norm_mul _ _⟩

theorem norm_chains (z : GaussianInt) {r : ℕ} (odd : Odd r) :
    (z-1).norm ∣ (z^r-1).norm ∧ (z+1).norm ∣ (z^r+1).norm := by
  exact ⟨norm_dvd (sub_one_dvd_pow_sub_one z r),
    norm_dvd (by simpa only [one_pow] using odd.add_dvd_pow_add_pow z (1 : GaussianInt))⟩

theorem eight_step : base^8 = (16 : GaussianInt) := by decide

theorem residue_table (j : Fin 8) (odd : Odd j.val) :
    ((base^j.val-1).norm % 3 = if j.val = 1 ∨ j.val = 3 then 1 else 2) ∧
    ((base^j.val+1).norm % 3 = if j.val = 1 ∨ j.val = 3 then 2 else 1) := by
  revert odd
  fin_cases j <;> decide

end Erdos1052.GaussianSeedLayers

#print axioms Erdos1052.GaussianSeedLayers.norm_factor
#print axioms Erdos1052.GaussianSeedLayers.norm_chains
#print axioms Erdos1052.GaussianSeedLayers.eight_step
#print axioms Erdos1052.GaussianSeedLayers.residue_table
