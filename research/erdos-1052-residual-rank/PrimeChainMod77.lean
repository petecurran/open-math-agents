import SieveForcedWalk
import Mathlib.Data.Nat.ModEq

/-! Exact contraction of the forward 128/2048 chain modulo 77.
All table, rank and distance entries are checked in Lean. The rows record
every letter after the first choice until the next retained residue. -/
namespace Erdos1052.PrimeChainMod77
open SieveForcedWalk
abbrev R := Fin 77
private def m (h : Bool) : ℕ := if h then 2048 else 128
private def go (v : R) (h : Bool) : R :=
  ⟨(m h*v.val+76)%77,Nat.mod_lt _ (by decide)⟩
private def valid (v : R) (h : Bool) : Bool :=
  decide (v.val.Coprime 77 ∧ (go v h).val.Coprime 77)

private def rank (v : R) : ℕ := (1424059811092640676792124767208112565798981783035337484067803730355344 >>> (3*v.val)) % 8
private def distance (v : R) : ℕ := (2921419400408514134453468245149198835851264272 >>> (2*v.val)) % 4
def anchor (v : R) : Bool := Nat.testBit 12120231574548772851754 v.val

def row (v : R) (h : Bool) : Shortcut R :=
  match v.val with
  | 1 => if h then ⟨1,[true,true]⟩ else ⟨59,[false,true]⟩
  | 3 => if h then ⟨64,[true]⟩ else ⟨59,[false,false]⟩
  | 5 => if h then ⟨59,[false,false]⟩ else ⟨26,[false,false,true]⟩
  | 12 => if h then ⟨12,[]⟩ else ⟨29,[false,true,true]⟩
  | 15 => if h then ⟨73,[]⟩ else ⟨71,[]⟩
  | 24 => if h then ⟨71,[true]⟩ else ⟨68,[]⟩
  | 26 => if h then ⟨40,[]⟩ else ⟨1,[false,true,true]⟩
  | 29 => if h then ⟨24,[]⟩ else ⟨15,[]⟩
  | 36 => if h then ⟨38,[]⟩ else ⟨64,[]⟩
  | 38 => if h then ⟨59,[true,false,true]⟩ else ⟨12,[]⟩
  | 40 => if h then ⟨68,[]⟩ else ⟨38,[false]⟩
  | 47 => if h then ⟨5,[]⟩ else ⟨73,[false]⟩
  | 57 => if h then ⟨3,[]⟩ else ⟨57,[]⟩
  | 59 => if h then ⟨57,[true]⟩ else ⟨5,[]⟩
  | 64 => if h then ⟨26,[false,true]⟩ else ⟨29,[]⟩
  | 68 => if h then ⟨47,[]⟩ else ⟨24,[false]⟩
  | 71 => if h then ⟨40,[false]⟩ else ⟨1,[]⟩
  | 73 => if h then ⟨36,[true]⟩ else ⟨26,[]⟩
  | _ => ⟨0,[]⟩

private def ok (v : R) (h : Bool) : Bool := valid v h && decide (rank (go v h)=rank v)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem checked : ∀ (v : R) (h : Bool),
    (valid v h=true → rank (go v h) ≤ rank v) ∧
    (ok v h=true → anchor v=false → distance (go v h)<distance v) ∧
    (anchor v=true → ok v h=true → anchor (row v h).dest=true ∧
      follows go ok (go v h) (row v h).tail (row v h).dest=true) := by decide

theorem compress (x label : ℕ → ℕ) (units : ∀ i, (x i).Coprime 247357937827)
    (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) :
    let r (t : ℕ) : R := ⟨x t % 77,Nat.mod_lt _ (by decide)⟩
    let bits (t : ℕ) := decide (label t=2048)
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ i, anchor (r (T i))=true) ∧
      ∀ i, let t := T i
           let arc := row (r t) (bits t)
           T (i+1)=t+(arc.tail.length+1) ∧ r (T (i+1))=arc.dest ∧
             read bits t (arc.tail.length+1)=bits t :: arc.tail := by
  let r (t : ℕ) : R := ⟨x t % 77,Nat.mod_lt _ (by decide)⟩
  let bits (t : ℕ) := decide (label t=2048)
  have dv : 77 ∣ 247357937827 := by decide
  have cop (i : ℕ) : (r i).val.Coprime 77 := by
    change (x i%77).gcd 77=1
    rw [←Nat.gcd_rec]; exact ((units i).coprime_dvd_right dv).symm
  have advance (i : ℕ) : r (i+1)=go (r i) (bits i) := by
    apply Fin.ext
    have mval : m (bits i)=label i := by
      rcases alphabet i with val|val <;> simp [m,bits,val]
    change x (i+1)%77=(m (bits i)*(x i%77)+76)%77
    rw [mval]
    have e := ((edges i).of_dvd dv).add_right 76
    have left : (x (i+1)+1+76)%77 = x (i+1)%77 := by
      rw [Nat.add_assoc]; exact Nat.add_mod_right _ _
    exact left.symm.trans (e.trans ((((Nat.mod_modEq (x i) 77).symm).mul_left (label i)).add_right 76))
  exact SieveForcedWalk.compress go valid rank distance anchor row
    (fun v h => (checked v h).1) ok (fun v h good eq => by simp [ok,good,eq])
    (fun v h => (checked v h).2.1) (fun v h => (checked v h).2.2) r bits advance (fun i => by
      change decide ((r i).val.Coprime 77 ∧ (go (r i) (bits i)).val.Coprime 77)=true
      rw [←advance i]; exact decide_eq_true ⟨cop i,cop _⟩)

#print axioms compress
end Erdos1052.PrimeChainMod77
