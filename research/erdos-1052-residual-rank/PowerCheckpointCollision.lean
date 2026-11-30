import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Erdos1052.PowerCheckpointCollision

/-- A dyadic checkpoint at a return of 2 modulo p shares the original prime. -/
theorem checkpoint_dvd {p t c q : ℕ} (ht : 2^t ≡ 1 [MOD p])
    (split : q = 2^t*c+1) (hp : p ∣ q) : p ∣ c+1 := by
  have congr : 2^t*c+1 ≡ c+1 [MOD p] := by simpa using (ht.mul_right c).add_right 1
  rw [split] at hp
  exact Nat.modEq_zero_iff_dvd.mp (congr.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp))

/-- If full predecessors above K propagate along the chain, the divisibility
collision forces its last checkpoint to be at most K. -/
theorem checkpoint_bound {p t c q K : ℕ} {full : Set ℕ} {x : ℕ → ℕ}
    (ht : 2^t ≡ 1 [MOD p]) (split : q = 2^t*c+1) (hp : p ∣ q)
    (start : x 0 ∈ full) (last : x t = c+1) (smaller : x t < q)
    (lowest : ∀ i ≤ t, x t ≤ x i)
    (unique : ∀ z ∈ full, p ∣ z → z = q)
    (step : ∀ i < t, x i ∈ full → K < x (i+1) → x (i+1) ∈ full) :
    x t ≤ K := by
  by_contra! bad
  have allFull : ∀ i ≤ t, x i ∈ full := by
    intro i
    induction i with
    | zero => exact fun _ => start
    | succ i ih =>
      intro hi
      exact step i (by omega) (ih (by omega)) (lt_of_lt_of_le bad (lowest _ hi))
  have divides : p ∣ x t := by
    rw [last]
    exact checkpoint_dvd ht split hp
  exact (Nat.ne_of_lt smaller) (unique _ (allFull t le_rfl) divides)

end Erdos1052.PowerCheckpointCollision

#print axioms Erdos1052.PowerCheckpointCollision.checkpoint_dvd
#print axioms Erdos1052.PowerCheckpointCollision.checkpoint_bound
