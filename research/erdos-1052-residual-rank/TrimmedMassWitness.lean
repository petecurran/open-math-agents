import OrderMassWitness

/-! Convert any absolute reciprocal-mass estimate after K deletions
into K+1 small distinct components. There is no ordering or enumeration assumption. -/
namespace Erdos1052.OrderMassWitness
open Finset

theorem many_small (S : Finset ℕ) (w : ℕ → ℕ) {P Q K : ℕ} (pp : 0<P) (qp : 0<Q)
    (pos : ∀ p ∈ S,0<w p)
    (mass : ∀ E ⊆ S,E.card ≤ K → (P:ℚ)/Q < ∑ p ∈ S \ E,(w p:ℚ)⁻¹) :
    K < (S.filter (fun p => P*w p < Q*(S.card-K))).card := by
  classical
  have enough : K ≤ S.card := by
    by_contra! short
    have h := mass S (by rfl) short.le
    simp only [sdiff_self] at h
    exact (not_lt_of_ge (by positivity)) h
  by_contra! few
  let C := S.filter (fun p => P*w p < Q*(S.card-K))
  have sub : C ⊆ S := filter_subset _ _
  obtain ⟨E,cov,inside,card⟩ := exists_subsuperset_card_eq sub few enough
  obtain ⟨p,mem,small⟩ := witness (S \ E) w pp qp
    (fun p hp => pos p (mem_sdiff.mp hp).1) (mass E inside card.le)
  rw [card_sdiff_of_subset inside,card] at small
  exact (mem_sdiff.mp mem).2 (cov (mem_filter.mpr ⟨(mem_sdiff.mp mem).1,small⟩))

#print axioms many_small
end Erdos1052.OrderMassWitness
