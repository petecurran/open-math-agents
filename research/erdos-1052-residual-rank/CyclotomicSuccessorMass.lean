import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! The factorization and total degree of a prime-power successor. -/

namespace Erdos1052.CyclotomicSuccessorMass
open Polynomial

theorem index_subset {e : ℕ} (he : 0 < e) :
    e.divisors ⊆ (2*e).divisors := by
  intro d hd
  exact Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_left _ _), by positivity⟩

theorem total_degree {e : ℕ} (he : 0 < e) :
    (∑ m ∈ (2*e).divisors \ e.divisors, Nat.totient m) = e := by
  have split := Finset.sum_sdiff (index_subset he) (f := Nat.totient)
  rw [Nat.sum_totient, Nat.sum_totient] at split
  omega

theorem successor_product {e : ℕ} (he : 0 < e) :
    (∏ m ∈ (2*e).divisors \ e.divisors, cyclotomic m ℤ) = X^e+1 := by
  have split := Finset.prod_sdiff (index_subset he) (f := fun m => cyclotomic m ℤ)
  rw [prod_cyclotomic_eq_X_pow_sub_one he,
      prod_cyclotomic_eq_X_pow_sub_one (show 0 < 2*e by positivity)] at split
  have nonzero : (X : ℤ[X])^e-1 ≠ 0 := by simpa using (X_pow_sub_C_ne_zero he (1:ℤ))
  apply mul_right_cancel₀ nonzero
  rw [split, show 2*e=e+e by omega, pow_add]
  ring

theorem odd_cofactor {e m : ℕ} (hm : m ∈ (2*e).divisors \ e.divisors) :
    ∃ d : ℕ, Odd d ∧ d ∣ e ∧ 2*e=m*d := by
  obtain ⟨hm2,hn⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨dm,ne⟩ := Nat.mem_divisors.mp hm2
  obtain ⟨d,hd⟩ := dm
  have he : e ≠ 0 := by intro z; simp [z] at ne
  have odd : Odd d := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    apply hn
    refine Nat.mem_divisors.mpr ⟨⟨k,?_⟩,he⟩
    rw [hk, Nat.mul_add] at hd
    omega
  refine ⟨d,odd,?_,hd⟩
  have div : d ∣ 2*e := ⟨m,by simpa [Nat.mul_comm m d] using hd⟩
  exact (Nat.coprime_two_left.mpr odd).symm.dvd_of_dvd_mul_left div

end Erdos1052.CyclotomicSuccessorMass
#print axioms Erdos1052.CyclotomicSuccessorMass.total_degree
#print axioms Erdos1052.CyclotomicSuccessorMass.successor_product
#print axioms Erdos1052.CyclotomicSuccessorMass.odd_cofactor
