import SieveRankLayers

/-! Certify the labelled paths used to contract a finite residue graph. -/
namespace Erdos1052.SieveForcedWalk

/-- The consecutive letters beginning at t. -/
def read (h : ℕ → Bool) (t : ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => h t :: read h (t+1) k

structure Shortcut (V : Type*) where
  dest : V
  tail : List Bool
  deriving Inhabited

/-- Each interior vertex has exactly the recorded viable exit. -/
def follows {V : Type*} [DecidableEq V] (go : V → Bool → V) (ok : V → Bool → Bool)
    (v : V) (word : List Bool) (dest : V) : Bool :=
  match word with
  | [] => decide (v=dest)
  | h::w => ok v h && !ok v (!h) && follows go ok (go v h) w dest

theorem follows_sound {V : Type*} [DecidableEq V] {go : V → Bool → V} {ok : V → Bool → Bool}
    {x : ℕ → V} {bits : ℕ → Bool} (step : ∀ i, x (i+1)=go (x i) (bits i))
    (live : ∀ i, ok (x i) (bits i)=true) {dest : V} (w : List Bool) (i : ℕ)
    (cert : follows go ok (x i) w dest=true) :
    read bits i w.length=w ∧ x (i+w.length)=dest := by
  induction w generalizing i with
  | nil => simpa [follows, read] using cert
  | cons b w ih =>
    simp only [follows, Bool.and_eq_true, Bool.not_eq_true'] at cert
    have same : bits i=b := by
      by_contra different
      have opp : bits i = !b := by cases e : bits i <;> cases b <;> simp_all
      have allowed := live i
      rw [opp, cert.1.2] at allowed
      contradiction
    have advance : x (i+1)=go (x i) b := by rw [step i,same]
    obtain ⟨words,ending⟩ := ih (i+1) (by rw [advance]; exact cert.2)
    constructor
    · simp [read,same,words]
    · simpa only [List.length_cons,show i+(w.length+1)=i+1+w.length by omega] using ending

/-- Once rank stabilizes, every visit to an anchor follows the row of the
shortcut table exactly, including its word in the original path. -/
theorem compress {V : Type*} [DecidableEq V] (go : V → Bool → V)
    (valid : V → Bool → Bool) (rank distance : V → ℕ) (anchor : V → Bool)
    (row : V → Bool → Shortcut V)
    (mono : ∀ v h, valid v h=true → rank (go v h) ≤ rank v)
    (ok : V → Bool → Bool)
    (viable : ∀ v h, valid v h=true → rank (go v h)=rank v → ok v h=true)
    (drop : ∀ v h, ok v h=true → anchor v=false → distance (go v h)<distance v)
    (cert : ∀ v h, anchor v=true → ok v h=true →
      anchor (row v h).dest=true ∧ follows go ok (go v h) (row v h).tail (row v h).dest=true)
    (x : ℕ → V) (bits : ℕ → Bool) (step : ∀ i, x (i+1)=go (x i) (bits i))
    (live : ∀ i, valid (x i) (bits i)=true) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ i, anchor (x (T i))=true) ∧
      ∀ i, let t := T i
           let r := row (x t) (bits t)
           T (i+1)=t+(r.tail.length+1) ∧ x (T (i+1))=r.dest ∧
             read bits t (r.tail.length+1)=bits t :: r.tail := by
  obtain ⟨start,eq⟩ := SieveRankLayers.stable_tail x rank
    (fun i => step i ▸ mono _ _ (live i))
  let y (i : ℕ) := x (start+i)
  let h (i : ℕ) := bits (start+i)
  have ys (i : ℕ) : y (i+1)=go (y i) (h i) := step (start+i)
  have yl (i : ℕ) : ok (y i) (h i)=true := viable _ _ (live (start+i)) (by
    change rank (go (x (start+i)) (bits (start+i)))=rank (x (start+i))
    rw [←step (start+i)]; exact (eq (i+1)).trans (eq i).symm)
  obtain ⟨first,_,hit⟩ := SieveRankLayers.visit (fun i => anchor (y i)=true)
    (fun i => distance (y i)) (fun i bad => by
      rw [ys i]; exact drop _ _ (yl i) (Bool.eq_false_iff.mpr bad)) 0
  let width (t : ℕ) := (row (y t) (h t)).tail.length + 1
  let A : ℕ → ℕ := Nat.rec first (fun _ t => t + width t)
  have recA (i : ℕ) : A (i+1) = A i + width (A i) := rfl
  have takeRow (t : ℕ) (act : anchor (y t)=true) :
      anchor (y (t+width t)) = true ∧ y (t+width t) = (row (y t) (h t)).dest ∧
        read h t (width t) = h t :: (row (y t) (h t)).tail := by
    obtain ⟨last,proof⟩ := cert _ _ act (yl t)
    let r := row (y t) (h t)
    obtain ⟨letters,ending⟩ := follows_sound ys yl r.tail (t+1) (by rw [ys t]; exact proof)
    have endAt : y (t+width t)=r.dest := by
      simpa only [width,r,show t + ((row (y t) (h t)).tail.length + 1) =
        t+1+(row (y t) (h t)).tail.length by omega] using ending
    exact ⟨endAt ▸ last,endAt,by simpa only [width,read] using congrArg (List.cons (h t)) letters⟩
  have act (j : ℕ) : anchor (y (A j))=true := by
    induction j with
    | zero => change anchor (y first)=true; simpa only [Nat.zero_add] using hit
    | succ j ih => exact (takeRow _ ih).1
  have readShift (i w : ℕ) : read bits (start+i) w = read h i w := by
    induction w generalizing i with
    | zero => rfl
    | succ w ih => exact congrArg (List.cons (h i)) (ih (i+1))
  refine ⟨fun i => start+A i,strictMono_nat_of_lt_succ (fun i => ?_),act,fun i => ?_⟩
  · rw [recA]; dsimp [width]; omega
  · dsimp only
    obtain ⟨_,endAt,letters⟩ := takeRow (A i) (act i)
    exact ⟨by rw [recA, Nat.add_assoc],endAt,(readShift _ _).trans letters⟩

#print axioms follows_sound
#print axioms compress
end Erdos1052.SieveForcedWalk
