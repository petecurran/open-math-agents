import Mathlib.Tactic

/-! Combine independently kernel-checked intervals of a finite certificate. -/
namespace Erdos1052.SieveFiniteBlocks

def Block (P : ℕ → Prop) (start width : ℕ) := ∀ i : Fin width, P (start+i.val)

theorem join {P : ℕ → Prop} {s n m : ℕ} (left : Block P s n) (right : Block P (s+n) m) :
    Block P s (n+m) := by
  intro i
  by_cases h : i.val<n
  · exact left ⟨i.val,h⟩
  · have bound := i.isLt
    have e : s+i.val=s+n+(i.val-n) := by omega
    rw [e]
    exact right ⟨i.val-n,by omega⟩

end Erdos1052.SieveFiniteBlocks
