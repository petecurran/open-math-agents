import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos1052.SeedPrimeLift

/-- A divisor gained at the last prime step contains the whole prime power
in the new index. -/
theorem whole_prime_power {q m d h : ℕ} (prime : q.Prime)
    (newDivisor : d ∣ q*m) (fresh : ¬ d ∣ m) (power : q^h ∣ q*m) :
    q^h ∣ d := by
  obtain ⟨c, hc⟩ := newDivisor
  have not_dvd : ¬ q ∣ c := by
    rintro ⟨j, rfl⟩
    apply fresh
    refine ⟨j, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left prime.pos
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hc
  have cop : (q^h).Coprime c := (prime.coprime_iff_not_dvd.mpr not_dvd).pow_left h
  rw [hc] at power
  exact cop.dvd_of_dvd_mul_right power

/-- When an element first becomes trivial after the last prime step, its
order contains every power of that prime dividing the new index. -/
theorem whole_order_power {G : Type*} [Monoid G] (g : G) {q m h : ℕ}
    (prime : q.Prime) (finalPower : g^(q*m) = 1) (earlierPower : g^m ≠ 1)
    (power : q^h ∣ q*m) : q^h ∣ orderOf g := by
  apply whole_prime_power prime (orderOf_dvd_of_pow_eq_one finalPower) _ power
  intro divides
  exact earlierPower (orderOf_dvd_iff_pow_eq_one.mp divides)

/-- A product with nonidentity residue has a full prime-power factor with
nonidentity residue. The modulus need not be prime. -/
theorem factor_residue {m n : ℕ} (positive : n ≠ 0) (nontriv : (n : ZMod m) ≠ 1) :
    ∃ p ∈ n.primeFactors, (p : ZMod m)^(n.factorization p) ≠ 1 := by
  by_contra! same
  apply nontriv
  have eqn := congrArg (fun x : ℕ => (x : ZMod m))
    (Nat.prod_primeFactors_pow_factorization (n := n) positive)
  push_cast at eqn
  rw [eqn]
  exact Finset.prod_eq_one fun p hp => same p hp

/-- Eight consecutive single binary shifts from 256*t+1 contain two
different multiples of 5 if the start is not one modulo 5. -/
theorem five_collision {t : ℕ} (positive : 0 < t) (active : ¬ 5 ∣ t) :
    ∃ i j : ℕ, i < j ∧ j ≤ 7 ∧
      5 ∣ 2^(8-i)*t+1 ∧ 5 ∣ 2^(8-j)*t+1 ∧ 2^(8-j)*t+1 < 2^(8-i)*t+1 := by
  have cases : t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
  rcases cases with h | h | h | h
  · exact ⟨2,6,by norm_num,by norm_num,by norm_num; omega,by norm_num; omega,
           by norm_num; omega⟩
  · exact ⟨3,7,by norm_num,by norm_num,by norm_num; omega,by norm_num; omega,
           by norm_num; omega⟩
  · exact ⟨1,5,by norm_num,by norm_num,by norm_num; omega,by norm_num; omega,
           by norm_num; omega⟩
  · exact ⟨0,4,by norm_num,by norm_num,by norm_num; omega,by norm_num; omega,
           by norm_num; omega⟩

end Erdos1052.SeedPrimeLift

#print axioms Erdos1052.SeedPrimeLift.whole_prime_power
#print axioms Erdos1052.SeedPrimeLift.whole_order_power
#print axioms Erdos1052.SeedPrimeLift.factor_residue
#print axioms Erdos1052.SeedPrimeLift.five_collision
