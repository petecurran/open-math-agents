import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Bound the reciprocal weight of all primitive binary seed primes, allowing
arbitrary binary exponents and arbitrarily many distinct seed primes. -/
namespace Erdos1052.PrimitiveSeedMass
open Finset

theorem positive_indices (s : Finset ℕ) (positive : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, (i : ℚ)⁻¹ ≤ harmonic s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s greater ih =>
    have outside : x ∉ s := fun mem => (lt_irrefl x) (greater x mem)
    have cover : insert x s ⊆ Icc 1 x := by
      intro i hi
      apply mem_Icc.mpr
      refine ⟨positive i hi,?_⟩
      rcases mem_insert.mp hi with rfl|hs
      · exact le_rfl
      · exact (greater i hs).le
    have bound := card_le_card cover
    simp [outside] at bound
    have pos : 0 < s.card+1 := by omega
    have last : (x : ℚ)⁻¹ ≤ ((s.card+1 : ℕ) : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast pos) (by exact_mod_cast bound)
    rw [sum_insert outside,card_insert_of_notMem outside,harmonic_succ,add_comm (harmonic _)]
    exact add_le_add last (ih (fun i hi => positive i (mem_insert_of_mem hi)))

theorem progression (s : Finset ℕ) (M : ℕ) (pos : 0<M)
    (idx : ℕ → ℕ) (indexed : ∀ p ∈ s, 0 < idx p ∧ p = M*idx p+1) :
    (M : ℚ) * (∑ p ∈ s, (p : ℚ)⁻¹) ≤ harmonic s.card := by
  have inj : Set.InjOn idx (↑s : Set ℕ) := by
    intro p hp q hq eq
    rw [(indexed p hp).2,(indexed q hq).2,eq]
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, ((idx p : ℕ) : ℚ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',eq⟩ := indexed p hp
      have den : 0 < (M : ℚ)*(idx p : ℚ) := by exact_mod_cast Nat.mul_pos pos hp'
      have pgt : (M : ℚ)*(idx p : ℚ) ≤ p := by exact_mod_cast (show M*idx p ≤ p by omega)
      calc
        _ ≤ (M : ℚ)*((M : ℚ)*(idx p : ℚ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ den pgt) (by positivity)
        _ = _ := by field_simp
    _ = ∑ i ∈ s.image idx, (i : ℚ)⁻¹ := by rw [Finset.sum_image inj]
    _ ≤ harmonic (s.image idx).card := positive_indices _ (by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact (indexed p hp).1)
    _ = harmonic s.card := by rw [card_image_of_injOn inj]

theorem seed_count (a : ℕ) (ha : 0 < a) (s : Finset ℕ) (sub : s ⊆ (2^a+1).primeFactors) :
    s.card ≤ a := by
  have prime p (hp : p ∈ s) := Nat.prime_of_mem_primeFactors (sub hp)
  have lb := Finset.pow_card_le_prod s id 2 (fun p hp => (prime p hp).two_le)
  have dvd := dvd_trans (Finset.prod_dvd_prod_of_subset s (2^a+1).primeFactors id sub)
    (Nat.prod_primeFactors_dvd (2^a+1))
  have ub := Nat.le_of_dvd (show 0 < 2^a+1 by positivity) dvd
  by_contra! bad
  have powBound : 2^(a+1) ≤ (2:ℕ)^s.card := Nat.pow_le_pow_right (by decide) bad
  have large : 2 ≤ (2:ℕ)^a := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) ha : (2:ℕ)^1 ≤ 2^a)
  simp only [id_eq] at lb ub
  rw [pow_succ] at powBound
  omega

theorem order_index (M p : ℕ) (hM : 0 < M) (prime : p.Prime)
    (order : orderOf (2 : ZMod p) = M) :
    0 < (p-1)/M ∧ p = M*((p-1)/M)+1 := by
  let _ : Fact (Nat.Prime p) := ⟨prime⟩
  have unit : (2 : ZMod p) ≠ 0 := by
    intro eq
    have z := order
    simp [eq] at z
    omega
  have dvd := ZMod.orderOf_dvd_card_sub_one unit
  rw [order] at dvd
  have prod := Nat.mul_div_cancel' dvd
  change 0 < (p-1)/(M) ∧ p = M*((p-1)/(M))+1
  have lo := prime.two_le
  constructor
  · apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at prod
    omega
  · omega

theorem at_order (a M : ℕ) (ha : 0<a) (hM : 0<M) (s : Finset ℕ) (sub : s ⊆ (2^a+1).primeFactors)
    (orders : ∀ p ∈ s, orderOf (2 : ZMod p) = M) :
    ((M : ℕ) : ℚ) * (∑ p ∈ s, (p : ℚ)⁻¹) ≤ harmonic a := by
  let idx (p : ℕ) := (p-1)/M
  have index (p : ℕ) (hp : p ∈ s) : 0 < idx p ∧ p = M*idx p+1 :=
    order_index M p hM (Nat.prime_of_mem_primeFactors (sub hp)) (orders p hp)
  refine (progression s _ (by omega) idx index).trans ?_
  have mono : Monotone harmonic := monotone_nat_of_le_succ (fun j => by rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))
  exact mono (seed_count a ha s sub)

theorem primitive (a : ℕ) (ha : 0<a) (s : Finset ℕ) (sub : s ⊆ (2^a+1).primeFactors)
    (orders : ∀ p ∈ s, orderOf (2 : ZMod p) = 2*a) :
    ((2*a : ℕ) : ℚ) * (∑ p ∈ s, (p : ℚ)⁻¹) ≤ harmonic a :=
  at_order a (2*a) ha (by omega) s sub orders

theorem threshold (a k : ℕ) (large : 2^k ≤ a) (s : Finset ℕ)
    (sub : s ⊆ (2^a+1).primeFactors) (orders : ∀ p ∈ s, orderOf (2 : ZMod p) = 2*a) :
    (∑ p ∈ s, (p : ℝ)⁻¹) ≤ ((k:ℝ)+1) / (2*2^k) := by
  have hk : 0 < (2:ℕ)^k := by positivity
  have ha : 0<a := lt_of_lt_of_le hk large
  have mass := primitive a ha s sub orders
  have mr : (2*(a:ℝ)) * (∑ p ∈ s, (p:ℝ)⁻¹) ≤ (harmonic a : ℝ) := by
    have castMass : ((((2*a : ℕ) : ℚ) * (∑ p ∈ s, (p:ℚ)⁻¹) : ℚ) : ℝ) ≤ (harmonic a : ℝ) := by exact_mod_cast mass
    push_cast at castMass
    exact castMass
  have ap : 0 < (a : ℝ) := by exact_mod_cast ha
  have kp : 0 < (2 : ℝ)^k := by positivity
  have cap : (2:ℝ)^k ≤ a := by exact_mod_cast large
  have ltlog := Real.log_le_sub_one_of_pos (div_pos ap kp)
  rw [Real.log_div ap.ne' kp.ne',Real.log_pow] at ltlog
  have two := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have klog : (k:ℝ)*Real.log 2 ≤ k := by
    apply (mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith) (Nat.cast_nonneg k)).trans
    simp
  have small := harmonic_le_one_add_log a
  have ratio : 1 ≤ (a:ℝ)/2^k := (one_le_div kp).mpr cap
  have hk' : (k:ℝ) ≤ (k:ℝ)*((a:ℝ)/2^k) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg k)
  have bound : (2*(a:ℝ)) * (∑ p ∈ s, (p:ℝ)⁻¹) ≤
      ((k:ℝ)+1)*((a:ℝ)/2^k) := by linarith
  field_simp at bound ⊢
  nlinarith

theorem outside_mass (a k : ℕ) (large : 2^k ≤ a) (s t : Finset ℕ) (ts : t ⊆ s)
    (sub : t ⊆ (2^a+1).primeFactors) (orders : ∀ p ∈ t, orderOf (2 : ZMod p) = 2*a)
    (h : ℝ) (lower : h < ∑ p ∈ s, (p : ℝ)⁻¹) :
    h - ((k:ℝ)+1)/(2*2^k) < ∑ p ∈ s \ t, (p : ℝ)⁻¹ := by
  have part := threshold a k large t sub orders
  have total := Finset.sum_sdiff ts (f := fun p : ℕ => (p:ℝ)⁻¹)
  linarith

theorem shared_threshold (a : ℕ) (large : 2^42 ≤ a) (s t : Finset ℕ) (ts : t ⊆ s)
    (sub : t ⊆ (2^a+1).primeFactors) (orders : ∀ p ∈ t, orderOf (2 : ZMod p) = 2*a)
    (lower : (1:ℝ)/10^11 < ∑ p ∈ s, (p : ℝ)⁻¹) :
    (1:ℝ)/(2*10^11) < ∑ p ∈ s \ t, (p : ℝ)⁻¹ := by
  have result := outside_mass a 42 large s t ts sub orders _ lower
  exact lt_trans (by norm_num) result

theorem fixed_core_threshold (a : ℕ) (large : 4096 ≤ a) (s t : Finset ℕ) (ts : t ⊆ s)
    (sub : t ⊆ (2^a+1).primeFactors) (orders : ∀ p ∈ t, orderOf (2 : ZMod p) = 2*a)
    (lower : (1:ℝ)/500 < ∑ p ∈ s, (p : ℝ)⁻¹) :
    (1:ℝ)/2500 < ∑ p ∈ s \ t, (p : ℝ)⁻¹ := by
  have result := outside_mass a 12 large s t ts sub orders _ lower
  exact lt_trans (by norm_num) result

#print axioms outside_mass
#print axioms shared_threshold
#print axioms fixed_core_threshold
#print axioms threshold
#print axioms primitive
end Erdos1052.PrimitiveSeedMass
