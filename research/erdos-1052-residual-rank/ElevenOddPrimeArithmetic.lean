import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! At the odd exponent-eleven core, the small-divisor sieve and the exclusion
of all source components of length at least 100 imply primality. -/
namespace Erdos1052.ElevenOddPrime

def exceptions : Finset ℕ :=
  {1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}

theorem prime_of_sieve {a : ℕ} (ha : Odd a) (lower : 262 ≤ a)
    (sieve : ∀ d, 1 ≤ d → d ≤ 400 → d ∉ exceptions → a % (2*d) ≠ d)
    (noLarge : ∀ {d t : ℕ}, 3 ≤ d → 100 ≤ t → a = d*t → False) : a.Prime := by
  have proper {d t : ℕ} (hd : 2 ≤ d) (ht : 2 ≤ t) (eq : a=d*t) : t ≤ 13 := by
    have od : Odd d := ha.of_dvd_nat ⟨t,eq⟩
    have hd3 : 3 ≤ d := by obtain ⟨v,hv⟩ := od; omega
    have ts : t < 100 := by by_contra! h; exact noLarge hd3 h eq
    by_contra! big
    have outside : t ∉ exceptions := by
      simp only [exceptions,Finset.mem_insert,Finset.mem_singleton]
      omega
    apply sieve t (by omega) (by omega) outside
    obtain ⟨v,hv⟩ := od
    have raw : a=t+(2*t)*v := by rw [eq,hv]; ring
    rw [raw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine Nat.prime_def_lt'.mpr ⟨by omega,?_⟩
  intro d hd lt dvd
  obtain ⟨t,eq⟩ := dvd
  have ht : 2 ≤ t := by
    by_contra! small
    interval_cases t <;> simp_all
  have dt := proper hd ht eq
  have dd := proper ht hd (eq.trans (Nat.mul_comm d t))
  have bound := Nat.mul_le_mul dd dt
  omega

#print axioms prime_of_sieve
end Erdos1052.ElevenOddPrime
