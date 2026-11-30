import ElevenOddPrime
import BinaryPrimitive
import Mathlib.NumberTheory.Fermat

/-! Contract a simple prime value of the binary seed and preserve the fixed odd core.
This extends the event's prime-shift argument to arbitrary odd cofactors. -/
namespace Erdos1052.ElevenPrimeSeed
open BinaryBlockExchange FriendlyBlocks

theorem seed_dvd {n a : ℕ} (perf : IsUnitaryPerfect n) (ha : n.factorization 2=a)
    (apos : 0 < a) : 2^a+1 ∣ 2*n := by
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),perf.2.ne'⟩
  rw [←(perfect_iff perf.2).mp perf]
  simpa [U,ha,Nat.add_comm] using
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) two)

theorem contract {n t k p : ℕ} (perf : IsUnitaryPerfect n)
    (ht : 0 < t) (hp : p.Prime) (p2 : p ≠ 2) (simpP : ¬p^2 ∣ n)
    (ha : n.factorization 2=t+k) (seed : 2^(t+k)+1=(2^k-1)*p) :
    ∃ x, IsUnitaryPerfect x ∧ x.factorization 2=t ∧ n=(2^k*p)*x := by
  let z := ordCompl[2] n
  have zpos : 0 < z := Nat.ordCompl_pos 2 perf.2.ne'
  have nz : n=2^(t+k)*z := by
    simpa only [z,←ha] using (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have d : p∣2*n := (seed ▸ dvd_mul_left _ _ : p ∣ 2^(t+k)+1).trans
    (seed_dvd perf ha (by omega))
  have pno2 : ¬p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have pn : p ∣ n := (hp.dvd_mul.mp d).resolve_left pno2
  rw [nz] at pn
  have pz := (hp.dvd_mul.mp pn).resolve_left (fun h => pno2 (hp.dvd_of_dvd_pow h))
  obtain ⟨m,hz⟩ := pz
  have mpos : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    rw [hm0,Nat.mul_zero] at hz
    omega
  have oddZ : Nat.Coprime 2 z := Nat.coprime_ordCompl Nat.prime_two perf.2.ne'
  have mdm : m ∣ z := hz ▸ dvd_mul_left _ _
  have hm := oddZ.of_dvd_right mdm
  have hpm : p.Coprime m := hp.coprime_iff_not_dvd.mpr (by
    intro h; apply simpP
    rw [nz,hz,pow_two]
    exact (Nat.mul_dvd_mul_left p h).trans (dvd_mul_left _ _))
  have form : n=(2^(t+k)*p)*m := by rw [nz,hz]; ring
  have lower : IsUnitaryPerfect (2^t*m) :=
    (binary_exchange (j:=1) ht (by decide) hp p2 hm hpm (by simpa using seed)).mp
      (by simpa [pow_one] using form ▸ perf)
  refine ⟨2^t*m,lower,binary_valuation mpos hm,?_⟩
  rw [form,pow_add]; ring

theorem shifted_prime {n t k p : ℕ} (perf : IsUnitaryPerfect n)
    (sole : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=3)
    (eleven : n.factorization 3=11) (ht : Odd t) (hp : p.Prime) (p2 : p≠2) (p3 : p≠3)
    (ha : n.factorization 2=t+k) (seed : 2^(t+k)+1=(2^k-1)*p) : t.Prime := by
  have htpos : 0 < t := by obtain ⟨s,hs⟩ := ht; omega
  have simple : ¬p^2 ∣ n := fun h => p3 ((sole p).mp ⟨hp,p2,h⟩)
  obtain ⟨x,up,v,fac⟩ := contract perf htpos hp p2 simple ha seed
  have hpPos := hp.pos
  have threeMissing : (2^k*p).factorization 3=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dz
    rcases Nat.prime_three.dvd_mul.mp dz with z|z
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow z)
    · exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp z).symm
  have v3 : x.factorization 3 = 11 := by
    rw [fac,Nat.factorization_mul (by positivity) up.2.ne', Finsupp.add_apply,threeMissing] at eleven
    omega
  have xv : x ∣ n := fac ▸ dvd_mul_left _ _
  have same : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ x ↔ r=3 := by
    intro r
    constructor
    · rintro ⟨pr,h2,sq⟩; exact (sole r).mp ⟨pr,h2,sq.trans xv⟩
    · rintro rfl
      exact ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
  have vx : padicValNat 2 x=t := (Nat.factorization_def x Nat.prime_two).symm.trans v
  exact vx ▸ ElevenOddPrime.odd_exponent_prime up same v3 (vx ▸ ht)

theorem prime_seed_twin {n a p : ℕ} (perf : IsUnitaryPerfect n)
    (sole : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=3)
    (eleven : n.factorization 3=11) (ha : n.factorization 2=a)
    (lo : 7 ≤ a) (od : Odd a) (hp : p.Prime) (seed : 2^a+1=3*p) :
    a.Prime ∧ (a-2).Prime ∧ a%3=1 := by
  have av : padicValNat 2 n=a := (Nat.factorization_def n Nat.prime_two).symm.trans ha
  have pa := av ▸ ElevenOddPrime.odd_exponent_prime perf sole eleven (av ▸ od)
  have big : 128 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) lo
  have shifted : a-2+2=a := by omega
  have lowerOdd : Odd (a-2) := by obtain ⟨d,eq⟩ := od; exact ⟨d-1,by omega⟩
  have lower := shifted_prime (t:=a-2) (k:=2) perf sole eleven lowerOdd hp
    (by omega) (by omega) (by rw [shifted,ha]) (by simpa [shifted] using seed)
  have away {d : ℕ} (prime : d.Prime) (large : 3<d) : d%3 ≠ 0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have h1 := away pa (by omega)
  have h2 := away lower (by omega)
  exact ⟨pa,lower,by omega⟩

theorem even_prime_seed {n a p : ℕ} (perf : IsUnitaryPerfect n)
    (sole : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=3)
    (eleven : n.factorization 3=11) (ha : n.factorization 2=a)
    (lo : 4 ≤ a) (ev : Even a) (hp : p.Prime) (seed : 2^a+1=p) : (a-1).Prime := by
  have big : 16 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) lo
  have shifted : a-1+1=a := by omega
  have lowerOdd : Odd (a-1) := by obtain ⟨d,eq⟩ := ev; exact ⟨d-1,by omega⟩
  apply shifted_prime (t:=a-1) (k:=1) perf sole eleven lowerOdd hp (by omega) (by omega)
  · rw [shifted,ha]
  · simpa [shifted] using seed

theorem even_fermat_index {n a : ℕ} (perf : IsUnitaryPerfect n)
    (sole : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=3)
    (eleven : n.factorization 3=11) (ha : n.factorization 2=a)
    (lo : 4 ≤ a) (ev : Even a) (prime : (2^a+1).Prime) :
    ∃ b, a=2^b ∧ b.Prime ∧ (2^b-1).Prime := by
  obtain ⟨b,e⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : a≠0) prime
  have mers := even_prime_seed perf sole eleven ha lo ev prime rfl
  rw [e] at mers
  have ne : b≠1 := by rintro rfl; norm_num at e; omega
  exact ⟨b,e,(Nat.prime_of_pow_sub_one_prime ne mers).2,mers⟩

#print axioms even_fermat_index
#print axioms prime_seed_twin
#print axioms even_prime_seed
#print axioms seed_dvd
#print axioms contract
#print axioms shifted_prime
end Erdos1052.ElevenPrimeSeed
