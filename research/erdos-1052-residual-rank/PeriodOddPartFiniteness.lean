import PeriodOddPart

/-! A linear bound on a common period forces its odd part to approach
the binary exponent along any infinite family of unitary perfect numbers. -/

namespace Erdos1052.PeriodOddPart
open Finset EvenPeriodWeight

private theorem mersenne_count (k m : ℕ) (mp : 0 < m) :
    k * (2 ^ m - 1 : ℕ).primeFactors.card ≤ m + k * 2 ^ k := by
  let X := 2 ^ m - 1
  let S := X.primeFactors
  let T := S.filter (fun p => 2 ^ k ≤ p)
  let U := S.filter (fun p => ¬ 2 ^ k ≤ p)
  have pos : 0 < X := by dsimp [X]; have := Nat.one_lt_two_pow mp.ne'; omega
  have large : k * T.card ≤ m := by
    have lower := pow_card_le_prod T id (2 ^ k) (fun p hp => (mem_filter.mp hp).2)
    have dvd := (prod_dvd_prod_of_subset T S id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd X)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact lower.trans ((Nat.le_of_dvd pos dvd).trans (Nat.sub_le ..))
  have small : U.card ≤ 2 ^ k := by
    have sub : U ⊆ range (2 ^ k) := fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
    simpa using card_le_card sub
  have split : T.card + U.card = S.card := card_filter_add_card_filter_not ..
  change k * S.card ≤ _
  rw [← split,Nat.mul_add]
  exact Nat.add_le_add large (Nat.mul_le_mul_left k small)

def price (k : ℕ) := ∑ p ∈ ScaledSeedCount.small k, ScaledSeedCount.cost k p

/-- One bound covers every power of two multiplying the common period's odd part. -/
theorem scaled {n a d : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (apos : 0 < a)
    (exp : n.factorization 2 = a) (dp : 0 < d) (s k : ℕ)
    (period : ∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ a + 1 → p ∣ 2 ^ (2 ^ s * d) - 1) :
    k * (a + 1) ≤ k * d + 2 * (a + d) + 4 * price k + 2 ^ s * d + k * 2 ^ k := by
  let m := 2 ^ s * d
  let card := fun t : ℕ => (2 ^ t + 1 : ℕ).primeFactors.card
  have seed (t : ℕ) (tp : 0 < t) : k * card t ≤ t + price k :=
    (ScaledSeedCount.count k t tp).trans (Nat.add_le_add_left (ScaledSeedCount.correction_le k t) t)
  have factor (t : ℕ) : weightFactor t ≤ 2 := by unfold weightFactor; split <;> omega
  have raw := budget up apos exp dp s period
  have reduce : a + 1 ≤ d + 2 * card a + 2 * card d + (2 ^ m - 1 : ℕ).primeFactors.card :=
    raw.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_right (card a) (factor a)) d) (Nat.mul_le_mul_right (card d) (factor d))) _)
  have mp : 0 < m := Nat.mul_pos (by positivity) dp
  change _ ≤ k * d + 2 * (a + d) + 4 * price k + m + k * 2 ^ k
  nlinarith only [Nat.mul_le_mul_left k reduce,seed a apos,seed d dp,mersenne_count k m mp]

/-- For fixed H and j, a period at most H*a with its odd part at most
(1-1/j)*a occurs for only finitely many unitary perfect numbers. -/
theorem finite_linear (j H : ℕ) (jp : 0 < j) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ d s : ℕ, 0 < d ∧
      j * d + n.factorization 2 ≤ j * n.factorization 2 ∧
      2 ^ s * d ≤ H * n.factorization 2 ∧ ∀ p ∈ n.primeFactors.erase 2,
        ¬ p ∣ 2 ^ n.factorization 2 + 1 → p ∣ 2 ^ (2 ^ s * d) - 1}.Finite := by
  let k := j * (H + 5)
  let B := 4 * price k + k * 2 ^ k
  apply (OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (B + 2)).subset
  rintro n ⟨perfect,d,s,dp,gap,short,period⟩
  let a := n.factorization 2
  change j * d + a ≤ j * a at gap
  change 2 ^ s * d ≤ H * a at short
  have ap : 0 < a := OMA.R_Erdos1052_erdos_1052_R4_H1_R1.even_of_unitary_perfect perfect
  have da : d ≤ a := Nat.le_of_mul_le_mul_left (show j * d ≤ j * a by omega) jp
  have save : k * d + (H + 5) * a ≤ k * a := by
    dsimp [k]; nlinarith only [Nat.mul_le_mul_left (H + 5) gap]
  have estimate := scaled perfect ap rfl dp s k period
  have bound : a ≤ B := by dsimp [B]; nlinarith only [estimate,save,short,da,Nat.zero_le k]
  exact ⟨perfect,(EvenPeriodFiniteness.prime_card perfect ap).trans (Nat.add_le_add_right bound 2)⟩

#print axioms scaled
#print axioms finite_linear
end Erdos1052.PeriodOddPart
