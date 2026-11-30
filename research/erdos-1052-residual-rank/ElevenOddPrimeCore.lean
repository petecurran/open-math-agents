import AcceptedElevenComponents

namespace Erdos1052.ElevenOddPrime

open ElevenComponents

/-- In the accepted source split for 3^11, only its quotient T must be large.
The cofactor d can be any odd integer at least three. -/
theorem no_large_divisor {n d T : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (eleven : n.factorization 3=11) (odd : Odd (padicValNat 2 n))
    (dlo : 3 ≤ d) (large : 100 ≤ T) (fact : padicValNat 2 n = d*T) : False := by
  let a := padicValNat 2 n
  change a=d*T at fact
  have tod : Odd T := odd.of_dvd_nat ⟨d, fact.trans (Nat.mul_comm d T)⟩
  have dod : Odd d := odd.of_dvd_nat ⟨T, fact⟩
  have long : 3 * T ≤ a := by rw [fact]; exact Nat.mul_le_mul_right T dlo
  obtain ⟨P, pr, balance⟩ := stripped perfect kernel eleven
  change (2 ^ a + 1) * 4096 * (∏ p ∈ P, (p + 1)) =
    2 ^ a * 6561 * (∏ p ∈ P, p) at balance
  have raw : (2 ^ a + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a - 12) * 3 ^ 8 * (∏ p ∈ P, p) := by
    have pw : (2 : ℕ) ^ a = 4096 * 2 ^ (a - 12) := by
      calc 2 ^ a = 2 ^ (12 + (a - 12)) := by congr 1; omega
           _ = 4096 * 2 ^ (a - 12) := by rw [pow_add]; norm_num
    rw [pw] at balance ⊢
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4096)
    linear_combination balance
  have fdiv : 2 ^ T + 1 ∣ 2 ^ a + 1 := by
    have hh := dod.nat_add_dvd_pow_add_pow (2 ^ T) 1
    simpa only [one_pow, ← pow_mul, mul_comm T d, ← fact] using hh
  obtain ⟨G, gf⟩ := fdiv
  exact source_split_excluded Erdos1052ElevenSmallComponents.small_excluded
    Erdos1052ElevenSmallComponents.four_excluded large long tod pr gf.symm raw


theorem prime_of_large {a : ℕ} (odd : Odd a) (lower : 10000 ≤ a)
    (excluded : ∀ {d t : ℕ}, 3 ≤ d → 100 ≤ t → a = d*t → False) : a.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨by omega,?_⟩
  intro d hd lt dvd
  obtain ⟨t,eq⟩ := dvd
  have ht : 2 ≤ t := by
    by_contra! small
    interval_cases t <;> simp_all
  have od := odd.of_dvd_nat (show d ∣ a from ⟨t,eq⟩)
  have ot := odd.of_dvd_nat (show t ∣ a from ⟨d,eq.trans (Nat.mul_comm d t)⟩)
  have hd3 : 3 ≤ d := by obtain ⟨v,h⟩ := od; omega
  have ht3 : 3 ≤ t := by obtain ⟨v,h⟩ := ot; omega
  by_cases tl : 100 ≤ t
  · exact excluded hd3 tl eq
  by_cases dl : 100 ≤ d
  · exact excluded ht3 dl (eq.trans (Nat.mul_comm d t))
  have bound := Nat.mul_le_mul (by omega : d ≤ 99) (by omega : t ≤ 99)
  omega

end Erdos1052.ElevenOddPrime
