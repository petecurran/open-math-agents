import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A branching, recurrent collection of length-k windows has more than
k members. Windows are read with the most recent letter first. -/
namespace Erdos1052.PrimeChainWordCounts

theorem branching_forces_many {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (List α))
    (live : ∀ w ∈ S, ∃ a : α, (a::w).take k ∈ S)
    (fork : ∃ w ∈ S, ∃ a b : α, a ≠ b ∧ (a::w).take k ∈ S ∧ (b::w).take k ∈ S) :
    k < S.card := by
  obtain ⟨w,hw,a,b,ne,ha,hb⟩ := fork
  let windows (j : ℕ) := S.image (List.take j)
  have grow (j : ℕ) (lt : j < k) : (windows j).card < (windows (j+1)).card := by
    have append_mem (t : List α) (z : α) (h : (z::t).take k ∈ S) :
        z :: t.take j ∈ windows (j+1) := by
      apply Finset.mem_image.mpr
      refine ⟨_,h,?_⟩
      rw [List.take_take, min_eq_left (by omega), List.take_succ_cons]
    have cover : windows j ⊆ (windows (j+1)).image List.tail := by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨z,hz⟩ := live v hv
      exact Finset.mem_image.mpr ⟨_,append_mem v z hz,rfl⟩
    have strict : ((windows (j+1)).image List.tail).card < (windows (j+1)).card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro same
      have injective := Finset.injOn_of_card_image_eq same
      have clash := injective (append_mem w a ha) (append_mem w b hb) rfl
      exact ne (List.cons.inj clash).1
    exact (Finset.card_le_card cover).trans_lt strict
  have lower (j : ℕ) (le : j ≤ k) : j < (windows j).card := by
    induction j with
    | zero =>
      exact Finset.card_pos.mpr ⟨_,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩
    | succ j ih =>
      have less := grow j (by omega)
      have prev := ih (by omega)
      omega
  exact (lower k le_rfl).trans_le Finset.card_image_le

/-- With at most k windows, each recurrent state can have only one next
letter. This applies inside each strongly connected component of any
finite observed window graph. -/
theorem unique_letter {α : Type*} [DecidableEq α] {k : ℕ} {S : Finset (List α)}
    (few : S.card ≤ k) (live : ∀ w ∈ S, ∃ a : α, (a::w).take k ∈ S)
    {w : List α} (hw : w ∈ S) {a b : α} (ha : (a::w).take k ∈ S) (hb : (b::w).take k ∈ S) :
    a = b := by
  by_contra ne
  exact (Nat.not_lt_of_ge few) (branching_forces_many S live ⟨w,hw,a,b,ne,ha,hb⟩)

#print axioms branching_forces_many
#print axioms unique_letter
end Erdos1052.PrimeChainWordCounts
