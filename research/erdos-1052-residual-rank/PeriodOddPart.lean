import EvenPeriodFiniteness

/-! An outside common period must have a large odd part, or the period
itself must be large compared with the binary exponent. -/
namespace Erdos1052.PeriodOddPart
open Finset EvenPeriodWeight

private theorem split_period {p e d : ℕ} (prime : p.Prime) (odd : p ≠ 2) (s : ℕ)
    (dvd : p ∣ 2 ^ (2 ^ s * d) - 1) :
    p ∣ 2 ^ d - 1 ∨ p ∣ 2 ^ d + 1 ∨ (p ^ e + 1).factorization 2 ≤ 1 := by
  induction s with
  | zero => left; simpa using dvd
  | succ s ih =>
    rw [show 2 ^ (s + 1) * d = 2 * (2 ^ s * d) by rw [pow_succ]; ring, split_square] at dvd
    rcases prime.dvd_mul.mp dvd with smaller | plus
    · exact ih smaller
    · cases s with
      | zero => exact Or.inr (Or.inl (by simpa using plus))
      | succ t =>
        rw [show 2 ^ (t + 1) * d = 2 * (2 ^ t * d) by rw [pow_succ]; ring] at plus
        exact Or.inr (Or.inr (square_seed_weight prime odd plus))

theorem budget {n a d : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (apos : 0 < a) (exp : n.factorization 2 = a) (dp : 0 < d) (s : ℕ)
    (period : ∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ a + 1 → p ∣ 2 ^ (2 ^ s * d) - 1) :
    a + 1 ≤ d + weightFactor a * (2 ^ a + 1 : ℕ).primeFactors.card
      + weightFactor d * (2 ^ d + 1 : ℕ).primeFactors.card
      + (2 ^ (2 ^ s * d) - 1 : ℕ).primeFactors.card := by
  classical
  let m := 2 ^ s * d
  let S := n.primeFactors.erase 2
  let w := fun p => (p ^ n.factorization p + 1).factorization 2
  let low := fun p : ℕ => p ∣ 2 ^ d - 1
  let seed := fun p : ℕ => p ∣ 2 ^ a + 1
  let plus := fun p : ℕ => p ∣ 2 ^ d + 1
  let full := fun p : ℕ => p ∣ 2 ^ m - 1
  have props (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors mem,odd⟩
  have cover (p : ℕ) (hp : p ∈ S) : w p ≤
      (if low p then w p else 0) + (if seed p then w p else 0)
      + (if plus p then w p else 0) + (if full p then 1 else 0) := by
    by_cases l : low p
    · simp only [if_pos l]; omega
    by_cases b : seed p
    · simp only [if_neg l,if_pos b,zero_add]; omega
    by_cases c : plus p
    · simp [l,b,c]
    have f := period p hp b
    have cost := (split_period (e := n.factorization p) (props p hp).1 (props p hp).2 s f).resolve_left l
    simpa [l,b,c,show full p from f,w] using cost.resolve_left c
  have total := sum_le_sum cover
  simp only [sum_add_distrib] at total
  have ds := OrderBinaryBudget.divisor_budget (2 ^ d - 1)
    (by have := Nat.one_lt_two_pow dp.ne'; omega) (S.filter low) (fun p => n.factorization p)
    (fun p hp => ⟨(props p (mem_filter.mp hp).1).1,(props p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have lowBound : ∑ p ∈ S.filter low,w p ≤ d := by
    have lim : 2 ^ (∑ p ∈ S.filter low,w p) < 2 ^ (d + 1) := by rw [pow_succ]; dsimp [w]; omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lim)
  have seedBound := seed_group a (S.filter seed) (fun p => n.factorization p)
    (fun p hp => ⟨(props p (mem_filter.mp hp).1).1,(props p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have plusBound := seed_group d (S.filter plus) (fun p => n.factorization p)
    (fun p hp => ⟨(props p (mem_filter.mp hp).1).1,(props p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have mp : 0 < m := Nat.mul_pos (by positivity) dp
  have sub : S.filter full ⊆ (2 ^ m - 1 : ℕ).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(props p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,
      by have := Nat.one_lt_two_pow mp.ne'; omega⟩
  have count : (∑ _p ∈ S.filter full, 1) ≤ (2 ^ m - 1 : ℕ).primeFactors.card := by
    simpa using card_le_card sub
  have mass : ∑ p ∈ S,w p = a + 1 := exp ▸ OutsideOrderBudget.total_weight up (exp ▸ apos)
  change (∑ p ∈ S.filter seed, w p) ≤ _ at seedBound
  change (∑ p ∈ S.filter plus, w p) ≤ _ at plusBound
  rw [sum_filter] at lowBound seedBound plusBound count
  change _ ≤ _ + (2 ^ m - 1 : ℕ).primeFactors.card
  rw [← mass]
  simp only [low,seed,plus,full] at total
  exact total.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lowBound seedBound) plusBound) count)

#print axioms budget
end Erdos1052.PeriodOddPart
