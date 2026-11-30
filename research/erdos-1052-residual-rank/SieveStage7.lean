import SievePackedTable

/-! Introduce sieve prime 7 and certify every original letter. This
layer retains 3 branch vertices and 0 deterministic cycles. -/
namespace Erdos1052.SieveStage7
open SievePackedTable SieveTraceGraph SieveForcedWalk SieveFiniteBlocks
abbrev V := Fin 7
abbrev W := Fin 3
private def g : Graph V := layer SieveDyadicOrbit.initial 7 (by decide)

private def rankCode (i : ℕ) := (64 >>> (1*i))%2

private def distCode (i : ℕ) := (20 >>> (1*i))%2

private def markCode (i : ℕ) := (3204 >>> (2*i))%4

private def arcDest (i : ℕ) := (176985 >>> (3*i))%8

private def tailCode (i : ℕ) := (384 >>> (2*i))%4

private def tailDict (i : ℕ) := (57 >>> (2*i))%4

private def newDest (i : ℕ) := (3705 >>> (2*i))%4

private def wordCode (i : ℕ) := (1732 >>> (2*i))%4

private def wordDict (i : ℕ) := (3866 >>> (3*i))%8

private def sel (i : ℕ) (h : Bool) := 2*i+(if h then 1 else 0)
private def rank (v : V) := rankCode v.val
private def distance (v : V) := distCode v.val
private def anchor (v : V) := markCode v.val != 0
private def index (v : V) : W := ⟨(markCode v.val-1)%3,Nat.mod_lt _ (by decide)⟩
private def row (v : V) (h : Bool) : Shortcut V :=
  let a := sel (index v).val h
  ⟨⟨arcDest a%7,Nat.mod_lt _ (by decide)⟩,decode (tailDict (tailCode a))⟩
private def ok (v : V) (h : Bool) := g.legal v h && decide (rank (g.go v h)=rank v)
private def c := contracted g anchor row
def graph : Graph W := dense 3 (by decide) (fun i h => newDest (sel i h))
    (fun i h => wordDict (wordCode (sel i h)))

private def facts (v : V) (h : Bool) : Prop :=
    (g.legal v h=true → rank (g.go v h)≤rank v) ∧
    (ok v h=true → anchor v=false → distance (g.go v h)<distance v) ∧
    (anchor v=true → ok v h=true → anchor (row v h).dest=true ∧
      follows g.go ok (g.go v h) (row v h).tail (row v h).dest=true) ∧
    (c.legal v h=true → index (c.go v h)=graph.go (index v) h ∧ graph.legal (index v) h=true ∧
      c.word v h=graph.word (index v) h)
private instance (v : V) (h : Bool) : Decidable (facts v h) := by unfold facts; infer_instance
private def atIndex (i : ℕ) : Prop := ∀ h : Bool, facts ⟨i%7,Nat.mod_lt _ (by decide)⟩ h
private instance (i : ℕ) : Decidable (atIndex i) := by unfold atIndex; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
private theorem b0_7 : Block atIndex 0 7 := by unfold Block; decide
private theorem checked (v : V) (h : Bool) : facts v h := by
  have hit := b0_7 v h
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt v.isLt] using hit

theorem fromEvent (x label : ℕ → ℕ) (units : ∀ i, (x i).Coprime 247357937827)
    (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) :
    Nonempty (Trace graph (fun i => decide (label i=2048))) := by
  let raw (i : ℕ) := decide (label i=2048)
  have before : Nonempty (Trace SieveDyadicOrbit.initial raw) := ⟨SieveDyadicOrbit.initialTrace _⟩
  obtain ⟨t⟩ := before
  let r (i : ℕ) : Fin 7 := ⟨x i%7, Nat.mod_lt _ (by decide)⟩
  have pr := SieveDyadicOrbit.project x label 247357937827 7 (by decide) (by decide) units alphabet edges
  have lifted : Trace g raw := layerTrace _ _ (by decide) raw t r pr.1 pr.2
  obtain ⟨short⟩ := contractTrace g rank distance anchor row
    (fun v h => (checked v h).1) ok (fun v h live eq => by simp [ok,live,eq])
    (fun v h => (checked v h).2.1) (fun v h => (checked v h).2.2.1) raw lifted
  exact ⟨mapTrace c graph index (fun v h => (checked v h).2.2.2) raw short⟩

#print axioms fromEvent
end Erdos1052.SieveStage7
