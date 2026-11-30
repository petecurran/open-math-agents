import SieveStage7

/-! Introduce sieve prime 11 and certify every original letter. This
layer retains 18 branch vertices and 0 deterministic cycles. -/
namespace Erdos1052.SieveStage11
open SievePackedTable SieveTraceGraph SieveForcedWalk SieveFiniteBlocks
abbrev V := Fin 33
abbrev W := Fin 18
private def g : Graph V := layer SieveStage7.graph 11 (by decide)

private def rankCode (i : ℕ) := (42970332050475013460 >>> (2*i))%4

private def distCode (i : ℕ) := (5764608931800358912 >>> (2*i))%4

private def markCode (i : ℕ) := (803589716827634141158474470015539496056096800 >>> (5*i))%32

private def arcDest (i : ℕ) := (1174057745447478282995581166544101795034004604298135599 >>> (5*i))%32

private def tailCode (i : ℕ) := (131433627673770065931 >>> (2*i))%4

private def tailDict (i : ℕ) := (3281 >>> (3*i))%8

private def newDest (i : ℕ) := (687421042419399228630980526597407624178608509545646122 >>> (5*i))%32

private def wordCode (i : ℕ) := (1604128389877851129568897734900137325498519 >>> (4*i))%16

private def wordDict (i : ℕ) := (33282143727756939362 >>> (5*i))%32

private def sel (i : ℕ) (h : Bool) := 2*i+(if h then 1 else 0)
private def rank (v : V) := rankCode v.val
private def distance (v : V) := distCode v.val
private def anchor (v : V) := markCode v.val != 0
private def index (v : V) : W := ⟨(markCode v.val-1)%18,Nat.mod_lt _ (by decide)⟩
private def row (v : V) (h : Bool) : Shortcut V :=
  let a := sel (index v).val h
  ⟨⟨arcDest a%33,Nat.mod_lt _ (by decide)⟩,decode (tailDict (tailCode a))⟩
private def ok (v : V) (h : Bool) := g.legal v h && decide (rank (g.go v h)=rank v)
private def c := contracted g anchor row
def graph : Graph W := dense 18 (by decide) (fun i h => newDest (sel i h))
    (fun i h => wordDict (wordCode (sel i h)))

private def facts (v : V) (h : Bool) : Prop :=
    (g.legal v h=true → rank (g.go v h)≤rank v) ∧
    (ok v h=true → anchor v=false → distance (g.go v h)<distance v) ∧
    (anchor v=true → ok v h=true → anchor (row v h).dest=true ∧
      follows g.go ok (g.go v h) (row v h).tail (row v h).dest=true) ∧
    (c.legal v h=true → index (c.go v h)=graph.go (index v) h ∧ graph.legal (index v) h=true ∧
      c.word v h=graph.word (index v) h)
private instance (v : V) (h : Bool) : Decidable (facts v h) := by unfold facts; infer_instance
private def atIndex (i : ℕ) : Prop := ∀ h : Bool, facts ⟨i%33,Nat.mod_lt _ (by decide)⟩ h
private instance (i : ℕ) : Decidable (atIndex i) := by unfold atIndex; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
private theorem b0_16 : Block atIndex 0 16 := by unfold Block; decide
private theorem b16_17 : Block atIndex 16 17 := by unfold Block; decide
private theorem b0_33 : Block atIndex 0 33 :=
  join (n := 16) (m := 17) b0_16 b16_17
private theorem checked (v : V) (h : Bool) : facts v h := by
  have hit := b0_33 v h
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt v.isLt] using hit

theorem fromEvent (x label : ℕ → ℕ) (units : ∀ i, (x i).Coprime 247357937827)
    (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) :
    Nonempty (Trace graph (fun i => decide (label i=2048))) := by
  let raw (i : ℕ) := decide (label i=2048)
  have before : Nonempty (Trace SieveStage7.graph raw) := SieveStage7.fromEvent x label units alphabet edges
  obtain ⟨t⟩ := before
  let r (i : ℕ) : Fin 11 := ⟨x i%11, Nat.mod_lt _ (by decide)⟩
  have pr := SieveDyadicOrbit.project x label 247357937827 11 (by decide) (by decide) units alphabet edges
  have lifted : Trace g raw := layerTrace _ _ (by decide) raw t r pr.1 pr.2
  obtain ⟨short⟩ := contractTrace g rank distance anchor row
    (fun v h => (checked v h).1) ok (fun v h live eq => by simp [ok,live,eq])
    (fun v h => (checked v h).2.1) (fun v h => (checked v h).2.2.1) raw lifted
  exact ⟨mapTrace c graph index (fun v h => (checked v h).2.2.2) raw short⟩

#print axioms fromEvent
end Erdos1052.SieveStage11
