import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Soundness lemmas for the ranks used to strip transient edges from prime
residue graphs, and for contracting forced paths between retained vertices. -/
namespace Erdos1052.SieveRankLayers

/-- Every infinite path with nonincreasing natural rank eventually uses
only equal-rank edges. The finite rank array needs only a local edge check. -/
theorem stable_tail {V : Type*} (state : ℕ → V) (rank : V → ℕ)
    (step : ∀ i, rank (state (i+1)) ≤ rank (state i)) :
    ∃ start, ∀ j, rank (state (start+j)) = rank (state start) := by
  have ex : ∃ k : ℕ, ∃ i, rank (state i)=k := ⟨_,0,rfl⟩
  classical
  obtain ⟨start,e⟩ := Nat.find_spec ex
  have mono := antitone_nat_of_succ_le (f := fun i => rank (state i)) step
  refine ⟨start,fun j => ?_⟩
  have lower := Nat.find_min' ex (show ∃ i, rank (state i)=rank (state (start+j)) from ⟨_,rfl⟩)
  exact le_antisymm (mono (by omega)) (e ▸ lower)

/-- If skipping a retained vertex decreases a natural distance, another
retained vertex occurs after every starting position within bounded time. -/
theorem visit (retain : ℕ → Prop) (distance : ℕ → ℕ)
    (drop : ∀ i, ¬retain i → distance (i+1)<distance i) (i : ℕ) :
    ∃ t ≤ distance i, retain (i+t) := by
  classical
  let aux (k : ℕ) := ∀ n : ℕ, distance n=k → ∃ t ≤ k, retain (n+t)
  have proof (k : ℕ) : aux k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n val
      by_cases here : retain n
      · exact ⟨0,Nat.zero_le _,by simpa using here⟩
      have down := drop n here
      obtain ⟨t,bound,hit⟩ := ih (distance (n+1)) (by omega) (n+1) rfl
      exact ⟨t+1,by omega,by simpa only [show n+(t+1)=n+1+t by omega] using hit⟩
  exact proof (distance i) i rfl

/-- Choosing the next retained time gives a strictly increasing subsequence.
All intermediate vertices on each contracted edge are unretained. -/
theorem successive_visits (retain : ℕ → Prop) (distance : ℕ → ℕ)
    (drop : ∀ i, ¬retain i → distance (i+1)<distance i) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ j, retain (T j)) ∧
       ∀ j i, T j < i → i < T (j+1) → ¬retain i := by
  classical
  have later (i : ℕ) : ∃ n : ℕ, i<n ∧ retain n := by
    obtain ⟨t,_,hit⟩ := visit retain distance drop (i+1)
    exact ⟨i+1+t,by omega,hit⟩
  let nextVisit (n : ℕ) := Nat.find (p := fun t : ℕ => n<t ∧ retain t) (later n)
  have good (n : ℕ) : n<nextVisit n ∧ retain (nextVisit n) := Nat.find_spec (later n)
  have minimal (n t : ℕ) (past : n<t) (hit : retain t) : nextVisit n ≤ t :=
    Nat.find_min' (later n) ⟨past,hit⟩
  let T : ℕ → ℕ := Nat.rec (nextVisit 0) (fun _ n => nextVisit n)
  have next (j : ℕ) : T (j+1) = nextVisit (T j) := rfl
  refine ⟨T,strictMono_nat_of_lt_succ (f := T) (fun j => (good (T j)).1),?_,?_⟩
  · intro j
    cases j with
    | zero => exact (good 0).2
    | succ j => exact (good (T j)).2
  · intro j i after before hit
    have least := minimal (T j) i after hit
    rw [next] at before
    omega

#print axioms stable_tail
#print axioms successive_visits
end Erdos1052.SieveRankLayers
