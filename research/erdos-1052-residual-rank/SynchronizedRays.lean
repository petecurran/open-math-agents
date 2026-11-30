import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A common jump schedule relates the normalized limits by rational
translations. A nonempty product of such translates of a transcendental
number is itself transcendental. -/
namespace Erdos1052.SynchronizedRays
open Polynomial Filter Topology

def scale (h : ℕ → ℕ) (n : ℕ) : ℝ := 2^(∑ i ∈ Finset.range n, h i)

theorem normalized_difference (q r h : ℕ → ℕ)
    (qs : ∀ i, q (i+1)+1=2^(h i)*q i) (rs : ∀ i, r (i+1)+1=2^(h i)*r i) (n : ℕ) :
    (r n : ℝ)/scale h n-(q n : ℝ)/scale h n=(r 0 : ℝ)-q 0 := by
  have raw (i : ℕ) : (r i : ℝ)-q i=scale h i*((r 0 : ℝ)-q 0) := by
    induction i with
    | zero => simp [scale]
    | succ i ih =>
      have a : (r (i+1) : ℝ)+1=(2 : ℝ)^(h i)*r i := by exact_mod_cast rs i
      have b : (q (i+1) : ℝ)+1=(2 : ℝ)^(h i)*q i := by exact_mod_cast qs i
      have e : scale h (i+1)=scale h i*(2 : ℝ)^(h i) := by
        simp [scale,Finset.sum_range_succ,pow_add]
      rw [e]
      linear_combination a-b+((2 : ℝ)^(h i))*ih
  have nz : scale h n ≠ 0 := by unfold scale; positivity
  rw [←sub_div,raw]
  field_simp

theorem limit_difference (q r h : ℕ → ℕ)
    (qs : ∀ i, q (i+1)+1=2^(h i)*q i) (rs : ∀ i, r (i+1)+1=2^(h i)*r i)
    (a b : ℝ) (qa : Tendsto (fun i => (q i : ℝ)/scale h i) atTop (𝓝 a))
    (rb : Tendsto (fun i => (r i : ℝ)/scale h i) atTop (𝓝 b)) :
    b-a=(r 0 : ℝ)-q 0 := by
  have allEq : (fun i => (r i : ℝ)/scale h i-(q i : ℝ)/scale h i)=
      fun _ => (r 0 : ℝ)-q 0 := funext (normalized_difference q r h qs rs)
  exact tendsto_nhds_unique (rb.sub qa) (allEq ▸ tendsto_const_nhds)

theorem product_transcendental {ι : Type*} (I : Finset ι) (used : I.Nonempty)
    (c : ι → ℚ) (x : ℝ) (tr : Transcendental ℚ x) :
    Transcendental ℚ (∏ i ∈ I, (x+(c i : ℝ))) := by
  let f : ℚ[X] := ∏ i ∈ I, (X+C (c i))
  have deg : f.natDegree=I.card := by
    rw [show f=∏ i ∈ I, (X+C (c i)) from rfl,
      natDegree_prod_of_monic I _ (fun i _ => monic_X_add_C (c i))]
    simp
  have mon : f.Monic := monic_prod_of_monic I _ (fun i _ => monic_X_add_C (c i))
  have evaluated := tr.aeval f (deg ▸ Finset.card_ne_zero.mpr used) (by
    rw [mon.leadingCoeff]; exact one_mem _)
  simpa [f] using evaluated

#print axioms limit_difference
#print axioms product_transcendental
end Erdos1052.SynchronizedRays
