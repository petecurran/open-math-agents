import Mathlib.Tactic

namespace Erdos1052.OrderedComponentGap

/-- The deficit of a product of factors in [0,1] never exceeds the sum
of their separate deficits. -/
theorem product_deficit {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (lo : ∀ i ∈ s, 0 ≤ w i) (hi : ∀ i ∈ s, w i ≤ 1) :
    1 - ∏ i ∈ s, (1-w i) ≤ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have l : ∀ i ∈ s, 0 ≤ w i := fun i h => lo i (Finset.mem_insert_of_mem h)
    have u : ∀ i ∈ s, w i ≤ 1 := fun i h => hi i (Finset.mem_insert_of_mem h)
    have prodHi : (∏ i ∈ s, (1-w i)) ≤ 1 := Finset.prod_le_one
      (fun i h => sub_nonneg.mpr (u i h)) (fun i h => by linarith [l i h])
    have pos := lo a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    nlinarith [ih l u, mul_nonneg pos (sub_nonneg.mpr prodHi)]

/-- If every remaining reciprocal deficit is at most 1/x, the exact
target bounds the least possible remaining component. -/
theorem smallest {ι : Type*} (s : Finset ι) (w : ι → ℚ) {x g : ℚ}
    (hx : 0 < x) (hg : 0 < g)
    (lo : ∀ i ∈ s, 0 ≤ w i) (hi : ∀ i ∈ s, w i ≤ 1)
    (weight : ∀ i ∈ s, w i ≤ 1/x) (gap : g = 1 - ∏ i ∈ s, (1-w i)) :
    x ≤ s.card / g := by
  have b := (product_deficit s w lo hi).trans (Finset.sum_le_sum weight)
  rw [←gap,Finset.sum_const,nsmul_eq_mul] at b
  apply (le_div_iff₀ hg).mpr
  have h := (mul_le_mul_of_nonneg_right b hx.le)
  field_simp at h
  linarith

/-- Enumeration by factorizations of the target covers the last pair. -/
theorem last_two {A B x y : ℤ}
    (h : B*(x+1)*(y+1)=A*x*y) :
    ((A-B)*x-B)*((A-B)*y-B)=A*B := by
  linear_combination -(A-B)*h

end Erdos1052.OrderedComponentGap

#print axioms Erdos1052.OrderedComponentGap.product_deficit
#print axioms Erdos1052.OrderedComponentGap.smallest
#print axioms Erdos1052.OrderedComponentGap.last_two
