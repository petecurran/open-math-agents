import PrimePowerPeriodEscape
import VerifiedUnitaryExamples

/-! The exact classification for one unrestricted exceptional odd prime.
The single exceptional factor is compared against the full tower bound. -/
namespace Erdos1052.PrimePowerPeriodOne
open Finset PrimePowerPeriodEscape PrimePowerPeriodMass PrimePowerPeriodHead PrimePowerPeriodTail
open scoped Classical

theorem three (b : ℕ) : eligible b 3 := by
  refine ⟨0,(PrimePowerPeriodLayer.order_test _ _).mpr ?_⟩
  simp

theorem five : eligible 2 5 := ⟨1,(PrimePowerPeriodLayer.order_test _ _).mpr (by decide)⟩

theorem eleven {b : ℕ} (bp : b.Prime) (no5 : b ≠ 5) : ¬ eligible b 11 := by
  rintro ⟨t,ht⟩
  have ord : orderOf (2 : ZMod 11) = 10 := (orderOf_eq_iff (by decide)).mpr (by decide)
  unfold fits at ht
  rw [ord] at ht
  have dv := (by decide : 5 ∣ 10).trans ht
  have d := (by decide : Nat.Prime 5).dvd_mul.mp dv
  have db := (by decide : Nat.Prime 5).dvd_of_dvd_pow (d.resolve_left (by decide))
  exact no5 ((Nat.prime_dvd_prime_iff_eq (by decide) bp).mp db).symm

theorem thirteen : ¬ eligible 3 13 := by
  rintro ⟨t,ht⟩
  have ord : orderOf (2 : ZMod 13) = 12 := (orderOf_eq_iff (by decide)).mpr (by decide)
  unfold fits at ht
  rw [ord] at ht
  have dv := (by decide : 2*2 ∣ 12).trans ht
  have d : 2 ∣ 3^t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv
  exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow d)

theorem seed_mem {n p a : ℕ} (up : IsUnitaryPerfect n) (a_eq : n.factorization 2=a)
    (ap : 0<a) (pp : p.Prime) (odd : p≠2) (dvd : p∣2^a+1) : p ∈ oddFactors n := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by omega),up.2.ne'⟩
  have div : 2^a+1 ∣ 2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R4.balance_eq up]
    simpa only [a_eq,Nat.add_comm] using
      (dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) two)
  have dn := (pp.dvd_mul.mp (dvd.trans div)).resolve_left
    (fun h => odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  exact mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨pp,dn,up.2.ne'⟩⟩

theorem singleton_bound {n b q : ℕ} (up : IsUnitaryPerfect n) (bp : b.Prime)
    (single : outside n b={q}) (s c : ℕ) (sp : 0<s) (sa : s≤n.factorization 2)
    (cp : 0<c) (cq : c≤q) : 2 < (1+(2^s:ℚ)⁻¹)*cap b*(1+(c:ℚ)⁻¹) := by
  have qm : q ∈ outside n b := by rw [single]; simp
  have mem := (mem_erase.mp (mem_filter.mp qm).1).2
  have upperQ : contribution n q ≤ 1+(c:ℚ)⁻¹ := by
    apply add_le_add_right
    exact inv_anti₀ (by exact_mod_cast cp) (by exact_mod_cast cq.trans (component_ge mem))
  have ip := inside_bound n bp
  have bpwr := binary_limit sa
  have qp : 0 < contribution n q := by dsimp [contribution]; positivity
  have innerNN : 0 ≤ ∏ p ∈ inside n b,contribution n p := prod_nonneg (fun p _ => by dsimp [contribution]; positivity)
  have realEq := balance up (sp.trans_le sa) b
  rw [single,prod_singleton,←mul_assoc] at realEq
  conv_lhs => rw [←realEq]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_right bpwr innerNN).trans_lt
      (mul_lt_mul_of_pos_left ip (by positivity))) qp)
  exact mul_le_mul_of_nonneg_left upperQ (mul_nonneg (by positivity : 0 ≤ 1+(2^s:ℚ)⁻¹) (innerNN.trans ip.le))

theorem classify {n b : ℕ} (up : IsUnitaryPerfect n) (bp : b.Prime)
    (one : (outside n b).card ≤ 1) : n=6 ∨ n=60 ∨ n=90 := by
  classical
  by_contra beyond
  have ap : 5≤n.factorization 2 := by
    by_contra! small
    exact beyond (OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent up small)
  have ne : (outside n b).Nonempty := by
    by_contra empty
    have h := escape_mass up bp beyond
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at h
    norm_num at h
  obtain ⟨q,qm⟩ := ne
  have single := eq_singleton_iff_unique_mem.mpr ⟨qm,fun r rm => card_le_one.mp one r rm q qm⟩
  obtain ⟨mem,no⟩ := mem_filter.mp qm
  obtain ⟨odd,listed⟩ := mem_erase.mp mem
  have qp := Nat.prime_of_mem_primeFactors listed
  have no3 : q ≠ 3 := fun eq => no (eq ▸ three b)
  have q5 : 5≤q := by
    by_contra! tiny
    exact (by decide : ∀ q<5, Nat.Prime q → q≠2 → q≠3 → False) q tiny qp odd no3
  have forced {p : ℕ} (pm : p ∈ oddFactors n) (exc : ¬eligible b p) : p=q :=
    card_le_one.mp one p (mem_filter.mpr ⟨pm,exc⟩) q qm
  by_cases b2 : b=2
  · subst b
    have no5 : q ≠ 5 := fun eq => no (eq ▸ five)
    have qsmall : q<11 := by
      by_contra! big
      have bad := singleton_bound up bp single 5 11 (by decide) ap (by decide) big
      norm_num [cap] at bad
    have seven := (by decide : ∀ q<11, Nat.Prime q → q≠2 → q≠3 → q≠5 → q=7) q qsmall qp odd no3 no5
    have a5 : n.factorization 2=5 := by
      by_contra other
      have bad := singleton_bound up bp single 6 7 (by decide) (by omega) (by decide) (by omega)
      norm_num [cap] at bad
    have eq11 := forced (seed_mem up a5 (by decide) (by decide : Nat.Prime 11) (by decide) (by decide))
      (eleven bp (by decide))
    omega
  · by_cases b3 : b=3
    · subst b
      have qsmall : q<7 := by
        by_contra! big
        have bad := singleton_bound up bp single 5 7 (by decide) ap (by decide) big
        norm_num [cap] at bad
      have eq5 := (by decide : ∀ q<7, 5≤q → Nat.Prime q → q=5) q qsmall q5 qp
      have a7 : n.factorization 2<7 := by
        by_contra! big
        have bad := singleton_bound up bp single 7 5 (by decide) big (by decide) q5
        norm_num [cap] at bad
      rcases (by omega : n.factorization 2=5 ∨ n.factorization 2=6) with h | h
      · have eq11 := forced (seed_mem up h (by decide) (by decide : Nat.Prime 11) (by decide) (by decide))
          (eleven bp (by decide))
        omega
      · have eq13 := forced (seed_mem up h (by decide) (by decide : Nat.Prime 13) (by decide) (by decide)) thirteen
        omega
    · have bad := singleton_bound up bp single 5 5 (by decide) ap (by decide) q5
      norm_num [cap,b2,b3] at bad

theorem classify_iff {n b : ℕ} (bp : b.Prime) :
    IsUnitaryPerfect n ∧ (outside n b).card ≤ 1 ↔ n=6 ∨ n=60 ∨ n=90 := by
  constructor
  · rintro ⟨up,one⟩
    exact classify up bp one
  · intro small
    have posUP : IsUnitaryPerfect n := by
      rcases small with rfl | rfl | rfl <;> exact VerifiedUnitaryExamples.of_balance (by decide) (by decide +kernel)
    refine ⟨posUP,?_⟩
    have listed : oddFactors n ⊆ {3,5} := by
      rcases small with rfl | rfl | rfl <;> decide +kernel
    have sub : outside n b ⊆ {5} := by
      intro p hp
      obtain ⟨pm,no⟩ := mem_filter.mp hp
      rcases mem_insert.mp (listed pm) with eq | yes
      · exact False.elim (no (eq ▸ three b))
      · exact yes
    exact (card_le_card sub).trans (by simp)

#print axioms classify_iff
end Erdos1052.PrimePowerPeriodOne
