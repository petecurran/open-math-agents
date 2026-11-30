import SieveDyadicOrbit
import SieveFiniteBlocks
import Mathlib.Logic.Equiv.Fin.Basic

/-! Dense finite tables for successive word-labelled residue graphs. -/
namespace Erdos1052.SievePackedTable
open SieveTraceGraph SieveForcedWalk

def unpack : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, code => code.testBit 0 :: unpack k (code/2)

/-- A leading high bit stores the length, including for words ending in zero. -/
def decode (code : ℕ) : List Bool := unpack code.log2 code

def dense (n : ℕ) (pos : 0<n) (destination word : ℕ → Bool → ℕ) : Graph (Fin n) where
  go v h := ⟨(destination v.val h-1)%n,Nat.mod_lt _ pos⟩
  legal v h := destination v.val h != 0
  word v h := decode (word v.val h)

def transport {V W : Type*} (g : Graph V) (e : V ≃ W) : Graph W where
  go v h := e (g.go (e.symm v) h)
  legal v h := g.legal (e.symm v) h
  word v h := g.word (e.symm v) h

def transportTrace {V W : Type*} (g : Graph V) (e : V ≃ W)
    (raw : ℕ → Bool) (t : Trace g raw) : Trace (transport g e) raw :=
  mapTrace g (transport g e) e (fun v h ok => by simp [transport,ok]) raw t

def layer {n : ℕ} (g : Graph (Fin n)) (p : ℕ) (pos : 0<p) : Graph (Fin (n*p)) :=
  transport (product g (SieveDyadicOrbit.next p pos) (fun v => v.val != 0)) finProdFinEquiv

def layerTrace {n : ℕ} (g : Graph (Fin n)) (p : ℕ) (pos : 0<p) (raw : ℕ → Bool)
    (t : Trace g raw) (r : ℕ → Fin p) (step : ∀ i, r (i+1)=SieveDyadicOrbit.next p pos (r i) (raw i))
    (units : ∀ i, (r i).val != 0) : Trace (layer g p pos) raw := by
  apply transportTrace _ finProdFinEquiv
  apply liftTrace _ _ _ _ t r step
  exact units

end Erdos1052.SievePackedTable
