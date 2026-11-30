import OMAReductions.R_Erdos1052_erdos_1052_R4
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Valuation supply at an odd prime of a unitary perfect number. -/

namespace Erdos1052.MissingComponentSupply
open Finset

def shifted (n q : ℕ) := q^n.factorization q + 1

/-- At any odd prime, the shifted full components pay exactly its valuation in n. -/
theorem balance {n p : ℕ} (up : IsUnitaryPerfect n) (pp : p.Prime) (odd : p ≠ 2) :
    (∑ q ∈ n.primeFactors, (shifted n q).factorization p) = n.factorization p := by
  have eq : (∏ q ∈ n.primeFactors, shifted n q) = 2*n := by
    simpa only [shifted,add_comm] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq up
  have values := congrArg (fun x : ℕ => x.factorization p) eq
  have no : ¬p ∣ 2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have positive : ∀ q ∈ n.primeFactors, shifted n q ≠ 0 := by
    intros; simp [shifted]
  simpa only [Nat.factorization_prod positive,
    Finsupp.finsetSum_apply,Nat.factorization_mul (by decide : 2 ≠ 0) up.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add] using values

/-- Distinct births from a common register each spend its entire p-adic valuation. -/
theorem register_budget {n p d : ℕ} (up : IsUnitaryPerfect n) (pp : p.Prime)
    (odd : p ≠ 2) (positive : d ≠ 0) (S : Finset ℕ) (sub : S ⊆ n.primeFactors)
    (pays : ∀ q ∈ S, d ∣ shifted n q) :
    S.card * d.factorization p ≤ n.factorization p := by
  calc
    S.card * d.factorization p = ∑ _q ∈ S, d.factorization p :=
      (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ q ∈ S, (shifted n q).factorization p := by
      apply sum_le_sum
      intro q hq
      exact (Nat.factorization_le_iff_dvd positive (by simp [shifted])).mpr (pays q hq) p
    _ ≤ ∑ q ∈ n.primeFactors, (shifted n q).factorization p :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = n.factorization p := balance up pp odd

/-- Once a shifted component pays the full p-power no other shift can pay even one p. -/
theorem exclusive {n p q r : ℕ} (up : IsUnitaryPerfect n) (pp : p.Prime) (odd : p ≠ 2)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (distinct : q ≠ r)
    (paid : p^n.factorization p ∣ shifted n q) : ¬p ∣ shifted n r := by
  intro other
  have enough := (pp.pow_dvd_iff_le_factorization (by simp [shifted])).mp paid
  have extra := (pp.dvd_iff_one_le_factorization (by simp [shifted])).mp other
  have sub : ({q,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hq
    · exact hr
  have bound := sum_le_sum_of_subset_of_nonneg sub (f:=fun i => (shifted n i).factorization p)
    (fun i _ _ => Nat.zero_le _)
  rw [balance up pp odd] at bound
  simp only [sum_pair distinct] at bound
  omega

theorem shared_prime_terminal {n p q r : ℕ} (up : IsUnitaryPerfect n) (pp : p.Prime)
    (odd : p ≠ 2) (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (qr : q ≠ r)
    (first : p ∣ shifted n q) (second : p ∣ shifted n r) :
    ∀ i ∈ n.primeFactors, ¬p^n.factorization p ∣ shifted n i := by
  intro i hi pay
  by_cases eq : i = q
  · subst i; exact exclusive up pp odd hq hr qr pay second
  · exact exclusive up pp odd hi hq eq pay first

/-- For odd binary exponent, an exact simple 3 has no odd child. -/
theorem odd_seed_stops_three {n q : ℕ} (up : IsUnitaryPerfect n)
    (binary : Odd (n.factorization 2)) (simple : n.factorization 3 = 1)
    (hq : q ∈ n.primeFactors) (oddq : q ≠ 2) : ¬3 ∣ shifted n q := by
  have positive := binary.pos
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization up.2.ne').mpr positive,up.2.ne'⟩
  have seed : 3 ∣ shifted n 2 := by
    simpa only [shifted,one_pow] using binary.nat_add_dvd_pow_add_pow 2 1
  apply exclusive up (p:=3) (by decide) (by decide) two hq oddq.symm
  simpa [simple] using seed

#print axioms balance
#print axioms register_budget
#print axioms exclusive
#print axioms shared_prime_terminal
#print axioms odd_seed_stops_three
end Erdos1052.MissingComponentSupply
