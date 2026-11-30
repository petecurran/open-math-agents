import PrimePowerPeriodEscape
import EvenPeriodFiniteness

/-! A reciprocal-mass lower bound produces small exact components.
The unconditional witness uses the kernel-checked uniform period bound. -/
namespace Erdos1052.OrderMassWitness
open Finset PrimePowerPeriodEscape
open scoped Classical

theorem witness (S : Finset ℕ) (w : ℕ → ℕ) {P Q : ℕ} (pp : 0<P) (qp : 0<Q)
    (pos : ∀ p ∈ S, 0<w p) (mass : (P:ℚ)/Q < ∑ p ∈ S,(w p:ℚ)⁻¹) :
    ∃ p ∈ S, P*w p < Q*S.card := by
  classical
  have cardPos : 0<S.card := by
    by_contra! zero
    have emp := card_eq_zero.mp (by omega : S.card=0)
    rw [emp,sum_empty] at mass
    exact (not_lt_of_ge (by positivity)) mass
  by_contra! large
  have per (p : ℕ) (hp : p∈S) : (w p:ℚ)⁻¹ ≤ (P:ℚ)/((Q:ℚ)*S.card) := by
    rw [←one_div,div_le_div_iff₀ (by exact_mod_cast pos p hp) (by positivity),one_mul]
    exact_mod_cast large p hp
  have total := sum_le_sum per
  simp only [sum_const,nsmul_eq_mul] at total
  have exactSum : (S.card:ℚ)*((P:ℚ)/((Q:ℚ)*S.card)) = (P:ℚ)/Q := by
    field_simp
  exact (not_lt_of_ge (total.trans_eq exactSum)) mass

theorem small_outside {n b : ℕ} (up : IsUnitaryPerfect n) (bp : b.Prime)
    (beyond : ¬ (n=6 ∨ n=60 ∨ n=90)) :
    ∃ p ∈ outside n b, 25*component n p < 256*(n.factorization 2+1) := by
  have positive (p : ℕ) (hp : p∈outside n b) : 0<component n p :=
    pow_pos (Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hp).1).2).pos _
  obtain ⟨p,mem,small⟩ := witness (outside n b) (component n) (P:=25) (Q:=256)
    (by decide) (by decide) positive (escape_mass up bp beyond)
  have ap : 0<n.factorization 2 := by
    by_contra! no
    exact beyond (OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent up (by omega))
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),up.2.ne'⟩
  have total := EvenPeriodFiniteness.prime_card up ap
  have size := card_erase_add_one two
  have le := card_le_card (filter_subset (fun p => ¬eligible b p) (oddFactors n))
  change (outside n b).card ≤ (n.primeFactors.erase 2).card at le
  refine ⟨p,mem,small.trans_le (Nat.mul_le_mul_left _ (by omega))⟩

theorem seed_in_period {a p : ℕ} (seed : p ∣ 2^a+1) :
    orderOf (2 : ZMod p) ∣ 2*a := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at zero
  have minus : (2 : ZMod p)^a = -1 := by linear_combination zero
  apply orderOf_dvd_of_pow_eq_one
  rw [Nat.mul_comm 2 a,pow_mul,minus]
  ring

theorem small_nonseed {n b h : ℕ} (up : IsUnitaryPerfect n) (bp : b.Prime)
    (expo : n.factorization 2=b^h) (beyond : ¬ (n=6 ∨ n=60 ∨ n=90)) :
    ∃ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2^(n.factorization 2)+1 ∧
      25*component n p < 256*(n.factorization 2+1) := by
  obtain ⟨p,mem,bound⟩ := small_outside up bp beyond
  obtain ⟨odd,out⟩ := mem_filter.mp mem
  refine ⟨p,odd,?_,bound⟩
  intro seed
  apply out
  refine ⟨h,?_⟩
  unfold PrimePowerPeriodTail.fits
  simpa only [expo] using seed_in_period seed

#print axioms small_outside
#print axioms small_nonseed
end Erdos1052.OrderMassWitness
