import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Check the completeness of a list of small prime divisors using
a balanced product of all integers through the cutoff. -/
namespace Erdos1052.PrimePowerPeriodHead

def block (start : ℕ) : ℕ → ℕ
  | 0 => start + 1
  | k+1 => block start k * block (start + 2^k) k

theorem dvd_block (start p k : ℕ) (lo : start < p) (hi : p ≤ start + 2^k) :
    p ∣ block start k := by
  induction k generalizing start with
  | zero =>
    simp only [pow_zero] at hi
    exact (show p = start + 1 by omega) ▸ dvd_refl _
  | succ k ih =>
    rw [block]
    by_cases left : p ≤ start + 2^k
    · exact dvd_mul_of_dvd_left (ih start lo left) _
    · rw [pow_succ] at hi
      exact dvd_mul_of_dvd_right (ih (start+2^k) (by omega) (by omega)) _

private theorem member_of_dvd {L : List ℕ} {q : ℕ} (qp : q.Prime)
    (prime : ∀ p ∈ L, p.Prime) (dvd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (qp.not_dvd_one dvd).elim
  | cons p tail ih =>
    rcases qp.dvd_mul.mp dvd with d | d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (prime p (by simp))).mp d))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => prime r (by simp [hr])) d))

theorem cover {X rest q : ℕ} (L : List ℕ) (prime : q.Prime) (small : q < 2^17)
    (factor : X = L.prod * rest) (cop : rest.Coprime (block 0 17))
    (listed : ∀ p ∈ L, p.Prime) (dvd : q ∣ X) : q ∈ L := by
  rw [factor] at dvd
  rcases prime.dvd_mul.mp dvd with head | remain
  · exact member_of_dvd prime listed head
  · have bad := Nat.dvd_gcd remain (dvd_block 0 q 17 prime.pos (by omega))
    rw [cop.gcd_eq_one] at bad
    exact (prime.not_dvd_one bad).elim

#print axioms cover
end Erdos1052.PrimePowerPeriodHead
