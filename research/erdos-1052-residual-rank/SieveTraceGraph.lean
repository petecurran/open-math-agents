import SieveWordExpansion

/-! Use the same interface before and after introducing a new sieve prime.
The time map refers throughout to the original sequence of multipliers. -/
namespace Erdos1052.SieveTraceGraph
open SieveForcedWalk SieveWordExpansion

structure Graph (V : Type*) where
  go : V → Bool → V
  legal : V → Bool → Bool
  word : V → Bool → List Bool

structure Trace {V : Type*} (g : Graph V) (raw : ℕ → Bool) where
  state : ℕ → V
  time : ℕ → ℕ
  increasing : StrictMono time
  step : ∀ i, state (i+1)=g.go (state i) (raw (time i))
  live : ∀ i, g.legal (state i) (raw (time i))=true
  elapsed : ∀ i, time (i+1)=time i+(g.word (state i) (raw (time i))).length
  letters : ∀ i, SieveForcedWalk.read raw (time i) (g.word (state i) (raw (time i))).length =
    g.word (state i) (raw (time i))

def product {V R : Type*} (g : Graph V) (next : R → Bool → R) (unit : R → Bool) :
    Graph (V × R) where
  go v h := (g.go v.1 h,walk next v.2 (g.word v.1 h))
  legal v h := g.legal v.1 h && allowed next unit v.2 (g.word v.1 h)
  word v h := g.word v.1 h

def liftTrace {V R : Type*} (g : Graph V) (next : R → Bool → R) (unit : R → Bool)
    (raw : ℕ → Bool) (t : Trace g raw) (res : ℕ → R)
    (steps : ∀ i, res (i+1)=next (res i) (raw i)) (units : ∀ i, unit (res i)=true) :
    Trace (product g next unit) raw where
  state i := (t.state i,res (t.time i))
  time := t.time
  increasing := t.increasing
  step i := (lift g.go g.word next unit t.state res (raw ∘ t.time) raw t.time
    t.step t.elapsed t.letters steps units i).1
  live i := by
    have ok := (lift g.go g.word next unit t.state res (raw ∘ t.time) raw t.time
      t.step t.elapsed t.letters steps units i).2
    simpa only [product, t.live i, Bool.true_and, Function.comp_apply] using ok
  elapsed := t.elapsed
  letters := t.letters

def contracted {V : Type*} (g : Graph V) (anchor : V → Bool) (row : V → Bool → Shortcut V) :
    Graph V where
  go v h := (row v h).dest
  legal v h := anchor v && anchor (row v h).dest
  word v h := expand g.go g.word v (h::(row v h).tail)

theorem contractTrace {V : Type*} [DecidableEq V] (g : Graph V)
    (rank distance : V → ℕ) (anchor : V → Bool) (row : V → Bool → Shortcut V)
    (mono : ∀ v h, g.legal v h=true → rank (g.go v h) ≤ rank v)
    (ok : V → Bool → Bool)
    (viable : ∀ v h, g.legal v h=true → rank (g.go v h)=rank v → ok v h=true)
    (drop : ∀ v h, ok v h=true → anchor v=false → distance (g.go v h)<distance v)
    (cert : ∀ v h, anchor v=true → ok v h=true →
      anchor (row v h).dest=true ∧ follows g.go ok (g.go v h) (row v h).tail (row v h).dest=true)
    (raw : ℕ → Bool) (t : Trace g raw) : Nonempty (Trace (contracted g anchor row) raw) := by
  let b := raw ∘ t.time
  obtain ⟨A,inc,anchors,arcs⟩ := compress g.go g.legal rank distance anchor row mono ok viable
    drop cert t.state b t.step t.live
  have words (i : ℕ) :
      let w := (contracted g anchor row).word (t.state (A i)) (b (A i))
      t.time (A (i+1))=t.time (A i)+w.length ∧
        SieveForcedWalk.read raw (t.time (A i)) w.length=w := by
    let arc := row (t.state (A i)) (b (A i))
    obtain ⟨tim,_,letters⟩ := arcs i
    have obs := expand_sound g.go g.word t.state b raw t.time t.step t.elapsed t.letters
      (A i) (arc.tail.length+1)
    change SieveForcedWalk.read b (A i) (arc.tail.length+1)=b (A i)::arc.tail at letters
    change A (i+1)=A i+(arc.tail.length+1) at tim
    dsimp only at obs
    rw [←tim,letters] at obs
    exact obs
  refine ⟨{ state := t.state ∘ A, time := t.time ∘ A,
            increasing := t.increasing.comp inc, step := fun i => (arcs i).2.1,
            live := ?_, elapsed := fun i => (words i).1, letters := fun i => (words i).2 }⟩
  intro i
  have nextAnchor := (arcs i).2.1 ▸ anchors (i+1)
  simpa only [contracted,b,Function.comp_apply,anchors i,Bool.true_and] using nextAnchor

/-- Replace a sparse residue identifier by its dense index, or replace a
computed arc table by a pointwise certified equivalent table. -/
def mapTrace {V W : Type*} (g : Graph V) (g' : Graph W) (f : V → W)
    (covers : ∀ v h, g.legal v h=true →
      f (g.go v h)=g'.go (f v) h ∧ g'.legal (f v) h=true ∧ g.word v h=g'.word (f v) h)
    (raw : ℕ → Bool) (t : Trace g raw) : Trace g' raw where
  state := f ∘ t.state
  time := t.time
  increasing := t.increasing
  step i := (congrArg f (t.step i)).trans (covers _ _ (t.live i)).1
  live i := (covers _ _ (t.live i)).2.1
  elapsed i := by simpa only [Function.comp_apply,←(covers _ _ (t.live i)).2.2] using t.elapsed i
  letters i := by simpa only [Function.comp_apply,←(covers _ _ (t.live i)).2.2] using t.letters i

#print axioms liftTrace
#print axioms contractTrace
#print axioms mapTrace
end Erdos1052.SieveTraceGraph
