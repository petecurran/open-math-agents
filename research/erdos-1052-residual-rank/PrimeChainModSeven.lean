import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! The first contraction in the forward 128/2048 sieve, with every original
letter preserved in the six resulting edges. -/
namespace Erdos1052.PrimeChainModSeven

abbrev Residue := Fin 7

def Anchor (r : Residue) : Prop := r = 1 ∨ r = 3 ∨ r = 5
instance (r : Residue) : Decidable (Anchor r) := by unfold Anchor; infer_instance

def multiplier (wide : Bool) : ℕ := if wide then 2048 else 128

def Step (r s : Residue) (wide : Bool) : Prop :=
  s ≠ 0 ∧ (s.val + 1) % 7 = (multiplier wide * r.val) % 7
instance (r s : Residue) (h : Bool) : Decidable (Step r s h) := by unfold Step; infer_instance

/-- A two-letter edge records both letters. A one-letter edge imposes no
restriction on the following letter. -/
def Block (r s : Residue) (h k : Bool) (length : ℕ) : Prop :=
  (r = 1 ∧ h = false ∧ length = 1 ∧ s = 1) ∨
  (r = 1 ∧ h = true  ∧ length = 1 ∧ s = 3) ∨
  (r = 3 ∧ h = false ∧ length = 1 ∧ s = 5) ∨
  (r = 3 ∧ h = true  ∧ k = true ∧ length = 2 ∧ s = 1) ∨
  (r = 5 ∧ h = false ∧ k = false ∧ length = 2 ∧ s = 3) ∨
  (r = 5 ∧ h = true  ∧ length = 1 ∧ s = 5)
instance (r s : Residue) (h k : Bool) (len : ℕ) : Decidable (Block r s h k len) := by
  unfold Block; infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ (r s t : Residue) (h k : Bool), r ≠ 0 →
    Step r s h → Step s t k →
    (Anchor s ∨ Anchor t) ∧ (Anchor r →
      (Anchor s ∧ Block r s h k 1) ∨ (Anchor t ∧ Block r t h k 2)) := by decide

/-- Every path in the modulus used in the event has a tail described by this
three-vertex graph. T indexes the original path, so an edge statement still
specifies the original labels at the correct offsets. -/
theorem compress (x label : ℕ → ℕ) (units : ∀ i, (x i).Coprime 247357937827)
    (alphabet : ∀ i, label i = 128 ∨ label i = 2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) :
    let r := fun i => (⟨x i % 7, Nat.mod_lt _ (by decide)⟩ : Residue)
    let h := fun i => decide (label i = 2048)
    ∃ T : ℕ → ℕ, T 0 ≤ 2 ∧ StrictMono T ∧ (∀ i, Anchor (r (T i))) ∧
      ∀ i, Block (r (T i)) (r (T (i+1))) (h (T i)) (h (T i+1)) (T (i+1) - T i) := by
  let r := fun i => (⟨x i % 7, Nat.mod_lt _ (by decide)⟩ : Residue)
  let h := fun i => decide (label i = 2048)
  change ∃ T : ℕ → ℕ, T 0 ≤ 2 ∧ StrictMono T ∧ (∀ i, Anchor (r (T i))) ∧
    ∀ i, Block (r (T i)) (r (T (i+1))) (h (T i)) (h (T i+1)) (T (i+1) - T i)
  have dv : 7 ∣ 247357937827 := by decide
  have nz (i : ℕ) : r i ≠ 0 := by
    intro z
    have rem : x i % 7 = 0 := congrArg Fin.val z
    have impossible := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero rem) dv
    rw [show (x i).gcd 247357937827 = 1 from units i] at impossible
    exact (by decide : ¬ 7 ∣ 1) impossible
  have step (i : ℕ) : Step (r i) (r (i+1)) (h i) := by
    refine ⟨nz _, ?_⟩
    change (x (i+1) % 7 + 1) % 7 = (multiplier (h i) * (x i % 7)) % 7
    have val : multiplier (h i) = label i := by
      rcases alphabet i with e | e <;> simp [h, multiplier, e]
    rw [val, Nat.mod_add_mod, Nat.mul_mod_mod]
    exact (edges i).of_dvd dv
  have row (i : ℕ) := table (r i) (r (i+1)) (r (i+2)) (h i) (h (i+1))
    (nz i) (step i) (step (i+1))
  classical
  obtain ⟨first, small, hit⟩ : ∃ t ≤ 2, Anchor (r t) := by
    rcases (row 0).1 with one | two
    · exact ⟨1, by decide, one⟩
    · exact ⟨2, by decide, two⟩
  let inc (i : ℕ) := if Anchor (r (i+1)) ∧ Block (r i) (r (i+1)) (h i) (h (i+1)) 1 then 1 else 2
  have next (i : ℕ) (atAnchor : Anchor (r i)) : Anchor (r (i+inc i)) ∧
      Block (r i) (r (i+inc i)) (h i) (h (i+1)) (inc i) := by
    dsimp [inc]
    split <;> rename_i c
    · exact c
    · exact ((row i).2 atAnchor).resolve_left c
  let T : ℕ → ℕ := Nat.rec first (fun _ t => t + inc t)
  have eqn (j : ℕ) : T (j+1) = T j + inc (T j) := rfl
  have allHit (j : ℕ) : Anchor (r (T j)) := by
    induction j with
    | zero => exact hit
    | succ j ih => exact (next _ ih).1
  refine ⟨T, small, strictMono_nat_of_lt_succ (fun i => ?_), allHit, fun i => ?_⟩
  · rw [eqn]; dsimp [inc]; split <;> omega
  · simpa only [eqn i, Nat.add_sub_cancel_left] using (next _ (allHit i)).2

#print axioms compress
end Erdos1052.PrimeChainModSeven
