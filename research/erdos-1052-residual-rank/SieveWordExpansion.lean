import SieveForcedWalk

/-! Lift a compressed graph to another residue modulus. Each edge still
records the original sequence of choices, including all intermediate states. -/
namespace Erdos1052.SieveWordExpansion
open SieveForcedWalk

theorem read_add (bits : ℕ → Bool) (t a b : ℕ) :
    SieveForcedWalk.read bits t (a+b) = SieveForcedWalk.read bits t a ++ SieveForcedWalk.read bits (t+a) b := by
  induction a generalizing t with
  | zero => simp [SieveForcedWalk.read]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [SieveForcedWalk.read, List.cons_append, ih]
    rw [show t+1+a=t+(a+1) by omega]

/-- Expand a sequence of compressed choices along its actual labelled path. -/
def expand {V : Type*} (go : V → Bool → V) (word : V → Bool → List Bool)
    (v : V) : List Bool → List Bool
  | [] => []
  | h::w => word v h ++ expand go word (go v h) w

theorem expand_sound {V : Type*} (go : V → Bool → V) (word : V → Bool → List Bool)
    (x : ℕ → V) (choice raw : ℕ → Bool) (T : ℕ → ℕ)
    (step : ∀ i, x (i+1)=go (x i) (choice i))
    (elapsed : ∀ i, T (i+1)=T i + (word (x i) (choice i)).length)
    (letters : ∀ i, SieveForcedWalk.read raw (T i) (word (x i) (choice i)).length=word (x i) (choice i))
    (i k : ℕ) :
    let w := expand go word (x i) (SieveForcedWalk.read choice i k)
    T (i+k)=T i+w.length ∧ SieveForcedWalk.read raw (T i) w.length=w := by
  induction k generalizing i with
  | zero => simp [SieveForcedWalk.read,expand]
  | succ k ih =>
    let first := word (x i) (choice i)
    let rest := expand go word (x (i+1)) (SieveForcedWalk.read choice (i+1) k)
    have e : T (i+1)=T i+first.length := elapsed i
    have r : SieveForcedWalk.read raw (T i) first.length=first := letters i
    obtain ⟨et,rt⟩ := ih (i+1)
    change T (i+1+k) = T (i+1)+rest.length at et
    change SieveForcedWalk.read raw (T (i+1)) rest.length=rest at rt
    simp only [SieveForcedWalk.read, expand, ←step i, List.length_append]
    change T (i+(k+1))=T i+(first.length+rest.length) ∧
      SieveForcedWalk.read raw (T i) (first.length+rest.length)=first++rest
    exact ⟨by rw [show i+(k+1)=i+1+k by omega,et,e,Nat.add_assoc],
      by rw [read_add,←e,r,rt]⟩

/-- Walk the raw letters at the new modulus. -/
def walk {R : Type*} (next : R → Bool → R) (u : R) : List Bool → R
  | [] => u
  | h::w => walk next (next u h) w

/-- Check every visited residue, including the two endpoints. -/
def allowed {R : Type*} (next : R → Bool → R) (unit : R → Bool) (u : R) :
    List Bool → Bool
  | [] => unit u
  | h::w => unit u && allowed next unit (next u h) w

theorem walk_read {R : Type*} (next : R → Bool → R) (unit : R → Bool)
    (r : ℕ → R) (bits : ℕ → Bool) (step : ∀ i, r (i+1)=next (r i) (bits i))
    (units : ∀ i, unit (r i)=true) (i k : ℕ) :
    walk next (r i) (SieveForcedWalk.read bits i k)=r (i+k) ∧
    allowed next unit (r i) (SieveForcedWalk.read bits i k)=true := by
  induction k generalizing i with
  | zero => simp [SieveForcedWalk.read, walk, allowed, units]
  | succ k ih =>
    simpa only [SieveForcedWalk.read,walk,allowed,units,Bool.true_and,←step i,
      show i+(k+1)=i+1+k by omega] using ih (i+1)

/-- Pair old anchors with their new-prime residue. A real compressed orbit
uses only edges whose entire word survives the new-prime test. -/
theorem lift {V R : Type*} (go : V → Bool → V) (word : V → Bool → List Bool)
    (next : R → Bool → R) (unit : R → Bool)
    (x : ℕ → V) (r : ℕ → R) (choice raw : ℕ → Bool) (T : ℕ → ℕ)
    (step : ∀ i, x (i+1)=go (x i) (choice i))
    (elapsed : ∀ i, T (i+1)=T i + (word (x i) (choice i)).length)
    (letters : ∀ i, SieveForcedWalk.read raw (T i) (word (x i) (choice i)).length=word (x i) (choice i))
    (rawStep : ∀ i, r (i+1)=next (r i) (raw i)) (units : ∀ i, unit (r i)=true)
    (i : ℕ) :
    (x (i+1),r (T (i+1)))=(go (x i) (choice i),walk next (r (T i)) (word (x i) (choice i))) ∧
    allowed next unit (r (T i)) (word (x i) (choice i))=true := by
  obtain ⟨endAt,ok⟩ := walk_read next unit r raw rawStep units (T i) (word (x i) (choice i)).length
  rw [letters i,←elapsed i] at endAt
  rw [letters i] at ok
  exact ⟨Prod.ext (step i) endAt.symm,ok⟩

#print axioms expand_sound
#print axioms lift
end Erdos1052.SieveWordExpansion
