import SieveTraceGraph
import Mathlib.Data.Nat.ModEq

/-! Start the word-labelled sieve from the exact modular recurrence in the
registered Erdős 1052 switching hypothesis. -/
namespace Erdos1052.SieveDyadicOrbit
open SieveTraceGraph

def initial : Graph (Fin 1) where
  go _ _ := 0
  legal _ _ := true
  word _ b := [b]

def initialTrace (raw : ℕ → Bool) : Trace initial raw where
  state _ := 0
  time := id
  increasing := strictMono_id
  step _ := rfl
  live _ := rfl
  elapsed _ := rfl
  letters _ := rfl

def multiplier (b : Bool) : ℕ := if b then 2048 else 128

def next (p : ℕ) (pos : 0<p) (v : Fin p) (b : Bool) : Fin p :=
  ⟨(multiplier b*v.val+(p-1))%p,Nat.mod_lt _ pos⟩

theorem project (x label : ℕ → ℕ) (D p : ℕ) (large : 1<p) (dv : p∣D)
    (units : ∀ i, (x i).Coprime D) (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD D]) :
    let r (i : ℕ) : Fin p := ⟨x i%p,Nat.mod_lt _ (by omega)⟩
    let raw (i : ℕ) := decide (label i=2048)
    (∀ i, r (i+1)=next p (by omega) (r i) (raw i)) ∧
      ∀ i, (r i).val != 0 := by
  let r (i : ℕ) : Fin p := ⟨x i%p,Nat.mod_lt _ (by omega)⟩
  constructor
  · intro i
    apply Fin.ext
    have mval : multiplier (decide (label i=2048))=label i := by
      rcases alphabet i with val|val <;> simp [multiplier,val]
    change x (i+1)%p=(multiplier (decide (label i=2048))*(x i%p)+(p-1))%p
    rw [mval]
    have e := ((edges i).of_dvd dv).add_right (p-1)
    have left : (x (i+1)+1+(p-1))%p=x (i+1)%p := by
      rw [show x (i+1)+1+(p-1)=x (i+1)+p by omega]; exact Nat.add_mod_right _ _
    exact left.symm.trans (e.trans ((((Nat.mod_modEq (x i) p).symm).mul_left (label i)).add_right (p-1)))
  · intro i
    have cop : (x i%p).gcd p=1 := by
      rw [←Nat.gcd_rec]; exact ((units i).coprime_dvd_right dv).symm
    change (x i%p != 0)=true
    by_contra h
    simp at h
    rw [h,Nat.gcd_zero_left] at cop
    omega

#print axioms project
end Erdos1052.SieveDyadicOrbit
