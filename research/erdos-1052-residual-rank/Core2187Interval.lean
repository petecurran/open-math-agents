import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Interface between an exponent-free forest gap and the event's exact core
3⁷ target. The residual identity and the odd-multiple divisibility lemma are
from R2.H2.R16. The prime in the residue class 2 modulo 3 uses @adammcarter's
R1.H2.R1.H1.R1 lemma. -/

namespace Erdos1052.Core2187Interval

def gain (P : Finset ℕ) : ℚ := ∏ q ∈ P, (((q : ℚ)+1)/q)

def eligible (P : Finset ℕ) : Prop :=
  ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23,137,547} : Finset ℕ)

def paid (P : Finset ℕ) (m : ℕ) : Prop :=
  m * (∏ q ∈ P, ordCompl[2] (q+1)) ∣ 243 * (∏ q ∈ P, q)

def seeded (P : Finset ℕ) : Prop :=
  (∃ m ∈ ({3,5,17,257} : Finset ℕ), paid P m) ∨
  ∃ z ∈ P, z % 3 = 2 ∧ (∃ t : ℕ, z ∣ 2^(16*t)+1) ∧ paid P z

/-- A purely arithmetic interval certificate. No binary exponent occurs in its endpoints. -/
def Gap : Prop := ∀ P : Finset ℕ, eligible P → seeded P →
  ¬ ((243/128 : ℚ) * (2^100/(2^100+1)) ≤ gain P ∧ gain P < 243/128)

theorem seed_cases {a : ℕ} {P : Finset ℕ} (hp : eligible P)
    (bal : (2^a+1)*(∏ q ∈ P, ordCompl[2] (q+1)) = 243*(∏ q ∈ P,q)) : seeded P := by
  have pay {m : ℕ} (hd : m ∣ 2^a+1) : paid P m := by
    unfold paid
    rw [← bal]
    exact mul_dvd_mul_right hd _
  have parts : a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 ∨ 16 ∣ a := by omega
  rcases parts with h | h | h | h | ⟨t, ht⟩
  · exact Or.inl ⟨3, by decide, pay (Core2187Finite.two_pow_add_one_dvd_of_odd_mul (d:=1) h)⟩
  · exact Or.inl ⟨5, by decide, pay (Core2187Finite.two_pow_add_one_dvd_of_odd_mul (d:=2) h)⟩
  · exact Or.inl ⟨17, by decide, pay (Core2187Finite.two_pow_add_one_dvd_of_odd_mul (d:=4) h)⟩
  · exact Or.inl ⟨257, by decide, pay (Core2187Finite.two_pow_add_one_dvd_of_odd_mul (d:=8) h)⟩
  · have mod3 : (2^a+1) % 3 = 2 := by
      have h : (2^16 : ℕ) ≡ 1 [MOD 3] := by decide
      simpa [ht, pow_mul, Nat.ModEq] using (h.pow t).add_right 1
    obtain ⟨z, hz, hd, hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ mod3
    have divides : z ∣ 243*(∏ q ∈ P,q) := by
      rw [← bal]
      exact hd.mul_right _
    have mem : z ∈ P := by
      rcases hz.dvd_mul.mp divides with h | h
      · change z ∣ 3^5 at h
        have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_three).mp (hz.dvd_of_dvd_pow h)
        omega
      · obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp h
        rwa [(Nat.prime_dvd_prime_iff_eq hz (hp q hq).1).mp hdiv]
    exact Or.inr ⟨z, mem, hm, ⟨t, ht ▸ hd⟩, pay hd⟩

theorem exponent_lt {a : ℕ} {P : Finset ℕ} (gap : Gap) (ha : 0 < a)
    (hp : eligible P)
    (bal : (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q)) : a < 100 := by
  by_contra! large
  have pos := fun q (hq : q ∈ P) => (hp q hq).1.pos
  apply gap P hp (seed_cases hp (Core2187Seed.residual_odd ha (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) bal))
  constructor
  · unfold gain
    rw [Core2187Seed.residual_mass_exact pos bal]
    have le : (2:ℚ)^100 ≤ 2^a := pow_le_pow_right₀ (by norm_num) large
    have frac : (2:ℚ)^100/(2^100+1) ≤ 2^a/(2^a+1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    rw [show (2*243 / (2:ℚ)^8) = 243/128 by norm_num]
    exact mul_le_mul_of_nonneg_left frac (by norm_num)
  · exact (Core2187Seed.residual_mass_lt pos bal).trans_le (by norm_num)

/-- A verified forest gap would close the exact event target. -/
theorem finite_of_gap (gap : Gap) : OMA.R_Erdos1052_erdos_1052_R2_H2_R16.H2 := by
  apply (Set.finite_lt_nat 100).subset
  intro a ha
  obtain ⟨_,low,S,_,_,hp,E⟩ := ha
  have pos : 0 < a := by omega
  have two := (dvd_pow_self 2 pos.ne').mul_right (3^7)
  have three := (dvd_pow_self 3 (by decide : 7 ≠ 0)).mul_left (2^a)
  have primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    fun p v => ⟨(hp p v).1, by rintro rfl; exact (hp _ v).2 two, by rintro rfl; exact (hp _ v).2 three⟩
  have bal : (2^a+1)*(1+3^7)*(∏p∈S,(p+1)) = 2^(a+1)*3^7*(∏p∈S,p) := by
    rw [Core2187Seed.sigma pos] at E
    have comm : (∏p∈S,(1+p)) = ∏p∈S,(p+1) := Finset.prod_congr rfl fun p _ => Nat.add_comm _ _
    rw [comm] at E
    rw [E,pow_succ (2:ℕ) a]
    ac_rfl
  obtain ⟨_,_,pp,res,_,_⟩ := Core2187Seed.residual pos primes bal
  exact exponent_lt gap pos pp res

end Erdos1052.Core2187Interval
