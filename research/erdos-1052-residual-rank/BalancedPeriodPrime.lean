import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-! A periodic mechanical word has two conjugates differing by an
adjacent exchange. This lemma supplies a sieve prime at which the
period multiplier is one and the exchanged multipliers differ. -/
namespace Erdos1052.BalancedPeriodPrime

private theorem growth (x n : ℕ) (large : 1<x) : (x-1)*(n+2)+1 < x^(n+2) := by
  obtain ⟨t,eq⟩ : ∃ t, x=t+2 := ⟨x-2,by omega⟩
  subst x
  have sub : t+2-1=t+1 := by omega
  rw [sub]
  induction n with
  | zero => simp only [Nat.zero_add,pow_two]; nlinarith [Nat.zero_le (t*t)]
  | succ n ih =>
    have exp : (n+1)+2=(n+2)+1 := by omega
    rw [exp,pow_succ]
    have p : 1≤(t+2)^(n+2) := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (t+1) p]

private theorem new_prime (g r : ℕ) (hg : 0<g) (hr : 1<r) :
    ∃ p : ℕ, p.Prime ∧ p∣(2^g)^r-1 ∧ ¬p∣2^g-1 := by
  let x := 2^g
  have hx : 1<x := one_lt_pow₀ (by decide) hg.ne'
  have hm : 1<x^r := one_lt_pow₀ hx (by omega)
  by_contra! bad
  have dv : x^r-1 ∣ (x-1)*r := by
    apply (Nat.factorization_le_iff_dvd (by omega) (Nat.mul_ne_zero (by omega) (by omega))).mp
    intro p
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases pd : p∣x^r-1
      · have px := bad p hp pd
        have p2 : p≠2 := by
          intro eq
          subst p
          have even : 2∣x := dvd_pow_self _ hg.ne'
          omega
        have nd : ¬p∣x := by
          intro z
          have both : p∣x-(x-1) := Nat.dvd_sub z px
          rw [show x-(x-1)=1 by omega] at both
          exact hp.not_dvd_one both
        let _ : Fact p.Prime := ⟨hp⟩
        have lift := padicValNat.pow_sub_pow (p:=p) (hp.odd_of_ne_two p2)
          hx px nd (show r≠0 by omega)
        simp only [one_pow] at lift
        simp only [Nat.factorization_def _ hp]
        exact lift.le
      · simp [Nat.factorization_eq_zero_of_not_dvd pd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have small := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) dv
  have big := growth x (r-2) hx
  rw [show r-2+2=r by omega] at big
  omega

theorem separating_prime (s d : ℕ) (hd : 0<d) (shorter : d<s) :
    ∃ p : ℕ, p.Prime ∧ p∣2^s-1 ∧ ¬p∣2^d-1 := by
  let g := s.gcd d
  have pos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gs : g∣s := Nat.gcd_dvd_left _ _
  have gd : g≤d := Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)
  obtain ⟨r,mul⟩ := gs
  have hr : 1<r := by
    by_contra! low
    interval_cases r <;> simp_all <;> omega
  obtain ⟨p,hp,ps,pg⟩ := new_prime g r pos hr
  have divS : p∣2^s-1 := by simpa only [mul,pow_mul] using ps
  refine ⟨p,hp,divS,fun divD => pg ?_⟩
  simpa only [Nat.pow_sub_one_gcd_pow_sub_one,g] using Nat.dvd_gcd divS divD

#print axioms separating_prime
end Erdos1052.BalancedPeriodPrime
