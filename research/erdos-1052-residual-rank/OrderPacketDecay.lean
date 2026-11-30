import SmallSeedPrimes
import Mathlib.Analysis.Real.Sqrt

/-! A family of unboundedly many order classes can have uniformly vanishing
reciprocal mass. This is the estimate needed for moving prime powers in the
odd part of the binary exponent. -/
namespace Erdos1052.OrderPacketDecay
open Finset

theorem one_order (m : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime) (orders : ∀ p ∈ s, orderOf (2 : ZMod p) = m) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤ 2 / Real.sqrt m := by
  have mass := SmallSeedPrimes.mass_at_order m hm s primes orders
  have castMass : (((m:ℚ) * (∑ p ∈ s, (p:ℚ)⁻¹) : ℚ) : ℝ) ≤ (harmonic m : ℝ) := by
    exact_mod_cast mass
  push_cast at castMass
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have sp := Real.sqrt_pos_of_pos mp
  have sq := Real.sq_sqrt mp.le
  have log := Real.log_le_sub_one_of_pos sp
  have twice : Real.log (m:ℝ) = 2*Real.log (Real.sqrt m) := by
    conv_lhs => rw [←sq,Real.log_pow]
    norm_num
  have bound := harmonic_le_one_add_log m
  have upper : (m:ℝ) * (∑ p ∈ s, (p:ℝ)⁻¹) ≤ 2*Real.sqrt m := by linarith
  apply (le_div_iff₀ sp).mpr
  apply (le_of_mul_le_mul_right ?_ sp)
  rw [mul_assoc,Real.mul_self_sqrt mp.le,mul_comm]
  exact upper

/-- A union of order classes A*l, ..., A*l^t costs at most
2/(sqrt(A)*(sqrt(l)-1)), independent of the height t. -/
theorem geometric (A l t : ℕ) (apos : 0 < A) (large : 1 < l) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime)
    (cover : ∀ p ∈ s, ∃ j < t, orderOf (2 : ZMod p) = A*l^(j+1)) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤ (2/Real.sqrt A)/(Real.sqrt l-1) := by
  classical
  let C : ℝ := 2/Real.sqrt A
  have Cp : 0 < C := by dsimp [C]; positivity
  let row (j : ℕ) := s.filter (fun p => orderOf (2 : ZMod p) = A*l^(j+1))
  let r : ℝ := Real.sqrt l
  have lp : 1 < (l:ℝ) := by exact_mod_cast large
  have rgt : 1 < r := by
    dsimp [r]
    exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using lp)
  have rp : 0 < r := by linarith
  have sqrtPow (n : ℕ) : Real.sqrt ((l:ℝ)^n) = r^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have bound (j : ℕ) : (∑ p ∈ row j, (p:ℝ)⁻¹) ≤ C/r^(j+1) := by
    have up := one_order (A*l^(j+1)) (by positivity) (row j)
      (fun p hp => primes p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)
    refine up.trans_eq ?_
    push_cast
    rw [Real.sqrt_mul (by positivity : 0≤(A:ℝ)),sqrtPow]
    dsimp only [C]
    ring
  have sub : s ⊆ (range t).biUnion row := by
    intro p hp
    obtain ⟨j,jt,o⟩ := cover p hp
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jt,mem_filter.mpr ⟨hp,o⟩⟩
  have geom (n : ℕ) : (∑ j ∈ range n, C/r^(j+1)) =
      C/(r-1)*(1-1/r^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ]
      field_simp [ne_of_gt (sub_pos.mpr rgt),rp.ne']
      ring
  calc
    _ ≤ ∑ p ∈ (range t).biUnion row, (p:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = ∑ j ∈ range t, ∑ p ∈ row j, (p:ℝ)⁻¹ := by
      apply sum_biUnion
      intro i _ j _ ij
      apply disjoint_left.mpr
      intro p pi pj
      have eq : A*l^(i+1)= A*l^(j+1) := (mem_filter.mp pi).2.symm.trans (mem_filter.mp pj).2
      have powers := Nat.eq_of_mul_eq_mul_left apos eq
      exact ij (Nat.succ.inj (Nat.pow_right_injective large powers))
    _ ≤ ∑ j ∈ range t, C/r^(j+1) := sum_le_sum (fun j _ => bound j)
    _ ≤ _ := by
      rw [geom]
      have pos : 0 ≤ C/(r-1) := by positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sub_le_self 1 (by positivity : 0 ≤ 1/r^t)) pos

theorem seed_order (k l t p : ℕ) (lp : l.Prime) (pp : p.Prime) (odd : p ≠ 2)
    (dvd : p ∣ 2^(2^k*l^t)+1) :
    ∃ j ≤ t, orderOf (2 : ZMod p) = 2^(k+1)*l^j := by
  let a := 2^k*l^t
  let m := orderOf (2 : ZMod p)
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have minus : (2 : ZMod p)^a = -1 := by dsimp [a]; linear_combination zero
  have both : m ∣ 2^(k+1)*l^t := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(k+1)*l^t=a*2 by dsimp [a]; ring]
    rw [pow_mul,minus]
    ring
  have notEarlier : ¬ m ∣ a := by
    intro div
    have one : (2 : ZMod p)^a=1 := orderOf_dvd_iff_pow_eq_one.mp div
    have z : (2 : ZMod p)=0 := by linear_combination minus-one
    exact odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)))
  obtain ⟨x,y,dx,dy,eq⟩ := exists_dvd_and_dvd_of_dvd_mul both
  obtain ⟨i,hi,ex⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
  obtain ⟨j,hj,ey⟩ := (Nat.dvd_prime_pow lp).mp dy
  rw [ex,ey] at eq
  have exactI : i=k+1 := by
    by_contra different
    apply notEarlier
    rw [eq]
    exact mul_dvd_mul (pow_dvd_pow 2 (by omega : i≤k)) (pow_dvd_pow l hj)
  exact ⟨j,hj,by simpa [m,exactI] using eq⟩

theorem moving_prime_power (k l t : ℕ) (lp : l.Prime) (s : Finset ℕ)
    (data : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ p ∣ 2^(2^k*l^t)+1 ∧
      orderOf (2 : ZMod p) ≠ 2^(k+1)) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤ (2/Real.sqrt (2^(k+1):ℕ))/(Real.sqrt l-1) := by
  apply geometric (2^(k+1)) l t (by positivity) lp.one_lt s (fun p hp => (data p hp).1)
  intro p hp
  obtain ⟨pp,odd,dvd,away⟩ := data p hp
  obtain ⟨j,jt,eq⟩ := seed_order k l t p lp pp odd dvd
  cases j with
  | zero => simp_all
  | succ j => exact ⟨j,by omega,eq⟩

#print axioms moving_prime_power
#print axioms one_order
#print axioms geometric
end Erdos1052.OrderPacketDecay
