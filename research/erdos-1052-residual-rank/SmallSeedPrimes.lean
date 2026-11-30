import PrimitiveSeedMass

/-! Limit the number of small prime divisors of the binary seed by separating
their multiplicative orders. The estimate is uniform in the binary exponent. -/
namespace Erdos1052.SmallSeedPrimes
open Finset

theorem number_at_order (m : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime)
    (orders : ∀ p ∈ s, orderOf (2 : ZMod p) = m) : s.card ≤ m := by
  have pos : 1 < (2:ℕ)^m := Nat.one_lt_pow (by omega) (by decide)
  have sub : s ⊆ (2^m-1).primeFactors := by
    intro p hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨primes p hp,?_,by omega⟩
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^m)]
    rw [←orders p hp,pow_orderOf_eq_one]
    simp
  have lo := Finset.pow_card_le_prod s id 2 (fun p hp => (primes p hp).two_le)
  have dvd := dvd_trans (Finset.prod_dvd_prod_of_subset s (2^m-1).primeFactors id sub)
    (Nat.prod_primeFactors_dvd (2^m-1))
  have hi := Nat.le_of_dvd (show 0 < 2^m-1 by omega) dvd
  simp only [id_eq] at lo hi
  by_contra! bad
  have too := (Nat.pow_le_pow_right (n:=2) (by decide) (show m ≤ s.card by omega))
  omega

theorem mass_at_order (m : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime) (orders : ∀ p ∈ s, orderOf (2 : ZMod p) = m) :
    (m : ℚ) * (∑ p ∈ s, (p:ℚ)⁻¹) ≤ harmonic m := by
  refine (PrimitiveSeedMass.progression s m hm (fun p => (p-1)/m)
    (fun p hp => PrimitiveSeedMass.order_index m p hm (primes p hp) (orders p hp))).trans ?_
  apply (monotone_nat_of_le_succ (f:=harmonic) (fun j => ?_)) (number_at_order m hm s primes orders)
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem order_class (m X : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime) (small : ∀ p ∈ s, p ≤ X)
    (orders : ∀ p ∈ s, orderOf (2 : ZMod p) = m) : s.card ≤ X.sqrt := by
  have size := number_at_order m hm s primes orders
  let index (p : ℕ) := (p-1)/m
  have repr (p : ℕ) (hp : p ∈ s) : 0 < index p ∧ p = m*index p+1 :=
    PrimitiveSeedMass.order_index m p hm (primes p hp) (orders p hp)
  have cardBound : s.card ≤ (Icc 1 (X/m)).card := by
    apply card_le_card_of_injOn index
    · intro p hp
      obtain ⟨lt,eq⟩ := repr p hp
      apply mem_Icc.mpr
      refine ⟨lt,(Nat.le_div_iff_mul_le hm).mpr ?_⟩
      rw [Nat.mul_comm]
      have := small p hp
      omega
    · intro p hp q hq same
      rw [(repr p hp).2,(repr q hq).2,same]
  simp at cardBound
  exact Nat.le_sqrt.mpr <| (Nat.mul_le_mul_left s.card size).trans
    ((Nat.le_div_iff_mul_le hm).mp cardBound)

theorem small_count (a X : ℕ) (ha : 0 < a) (s : Finset ℕ)
    (sub : s ⊆ (2^a+1).primeFactors) (small : ∀ p ∈ s, p ≤ X) :
    s.card ≤ (2*a).divisors.card * X.sqrt := by
  classical
  let ord (p : ℕ) := orderOf (2 : ZMod p)
  have covers : Set.MapsTo ord (↑s : Set ℕ) (↑(2*a).divisors : Set ℕ) := by
    intro p hp
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp (sub hp)
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at eq
    have square : (2 : ZMod p)^(2*a) = 1 := by
      rw [Nat.mul_comm,pow_mul]
      have minus : (2 : ZMod p)^a = -1 := by linear_combination eq
      rw [minus]; ring
    exact Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one square,by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise covers]
  calc
    _ ≤ ∑ _m ∈ (2*a).divisors, X.sqrt := by
      apply sum_le_sum
      intro m mem
      apply order_class m X (Nat.pos_of_mem_divisors mem)
      · intro p hp; exact Nat.prime_of_mem_primeFactors (sub (mem_filter.mp hp).1)
      · intro p hp; exact small p (mem_filter.mp hp).1
      · intro p hp; exact (mem_filter.mp hp).2
    _ = _ := by simp

theorem count_budget (a X : ℕ) (ha : 0 < a) (s : Finset ℕ)
    (sub : s ⊆ (2^a+1).primeFactors) :
    (X+1)^(s.card - (2*a).divisors.card * X.sqrt) ≤ 2^a+1 := by
  classical
  let little := s.filter (fun p => p ≤ X)
  let big := s \ little
  have ls : little ⊆ s := filter_subset _ _
  have bs : big ⊆ s := sdiff_subset
  have count := small_count a X ha little (ls.trans sub) (fun p hp => (mem_filter.mp hp).2)
  have split : big.card + little.card = s.card := card_sdiff_add_card_eq_card ls
  have smallExp : s.card - (2*a).divisors.card * X.sqrt ≤ big.card := by omega
  have lo := Finset.pow_card_le_prod big id (X+1) (by
    intro p hp
    have out := mem_sdiff.mp hp
    change X+1 ≤ p
    by_contra! bad
    exact out.2 (mem_filter.mpr ⟨out.1,by omega⟩))
  have dvd := dvd_trans (Finset.prod_dvd_prod_of_subset big (2^a+1).primeFactors id (bs.trans sub))
    (Nat.prod_primeFactors_dvd (2^a+1))
  exact (Nat.pow_le_pow_right (by omega) smallExp).trans (lo.trans (Nat.le_of_dvd (by positivity) dvd))

#print axioms mass_at_order
#print axioms count_budget
#print axioms order_class
#print axioms small_count
end Erdos1052.SmallSeedPrimes
