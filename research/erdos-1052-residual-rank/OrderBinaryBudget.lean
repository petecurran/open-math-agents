import PrimitiveSeedMass

/-! A set of prime bases dividing one odd number has an integer upper bound
on all the powers of two its shifted components can supply. -/
namespace Erdos1052.OrderBinaryBudget
open Finset

private theorem product_lower (S : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1-f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have mul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h p).2)
    have correction := mul_nonneg (h p).1 (sum_nonneg (fun q (_ : q∈S) => (h q).1))
    linarith

private theorem tail (B : ℕ) :
    ∑ i ∈ range B, (1/2:ℚ)^(i+2) = (1-(1/2:ℚ)^B)/2 := by
  induction B with
  | zero => norm_num
  | succ B ih =>
    rw [sum_range_succ,ih,pow_succ,pow_add]
    ring

theorem power_budget (S : Finset ℕ) (w : ℕ → ℕ)
    (base : ∀ p ∈ S, 2 ≤ p) (cap : ∀ p ∈ S, 2^(w p) ≤ p+1) :
    2^(∑ p ∈ S, w p) < 2 * ∏ p ∈ S, p := by
  classical
  let E := S.filter (fun p => p < 2^w p)
  let f (p : ℕ) : ℚ := if p ∈ E then (1/2:ℚ)^w p else 0
  have exc (p : ℕ) (h : p∈E) : 2^(w p) = p+1 ∧ 2 ≤ w p := by
    obtain ⟨mem,short⟩ := mem_filter.mp h
    have limit := cap p mem
    have low := base p mem
    have two : 2 ≤ w p := by
      by_contra! small
      interval_cases w p <;> simp at short <;> omega
    exact ⟨by omega,two⟩
  have h01 (p : ℕ) : 0 ≤ f p ∧ f p ≤ 1 := by
    dsimp [f]
    split_ifs
    · exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
    · norm_num
  let g (p : ℕ) := w p-2
  let B := (E.sup g)+1
  have small : E.image g ⊆ range B := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hp))
  have inj : Set.InjOn g E := by
    intro p hp q hq same
    have ⟨ep,wp⟩ := exc p hp
    have ⟨eq,wq⟩ := exc q hq
    change w p-2=w q-2 at same
    have equal : w p=w q := by omega
    rw [equal] at ep
    omega
  have loss : ∑ p ∈ S, f p < 1/2 := calc
    _ = ∑ p ∈ E, (1/2:ℚ)^w p := by
      rw [←sum_filter]
      congr 1
      ext p
      simp [E]
    _ = ∑ i ∈ E.image g, (1/2:ℚ)^(i+2) := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro p hp
      rw [show g p+2=w p from Nat.sub_add_cancel (exc p hp).2]
    _ ≤ ∑ i ∈ range B, (1/2:ℚ)^(i+2) := sum_le_sum_of_subset_of_nonneg small (fun _ _ _ => by positivity)
    _ < 1/2 := by
      rw [tail]
      have z : 0 < (1/2:ℚ)^B := by positivity
      linarith
  have ratios : ∀ p ∈ S, 1-f p ≤ (p:ℚ)/2^w p := by
    intro p hp
    have positive : (0:ℚ) < 2^w p := by positivity
    apply (le_div_iff₀ positive).mpr
    by_cases h : p∈E
    · simp only [f,if_pos h,one_div,inv_pow]
      have ep : (2:ℚ)^w p = p+1 := by exact_mod_cast (exc p h).1
      field_simp
      nlinarith
    · have large : 2^w p ≤ p := by
        by_contra! short
        exact h (mem_filter.mpr ⟨hp,short⟩)
      simpa [f,h] using (show (2:ℚ)^w p ≤ p by exact_mod_cast large)
  have bound := (show (1/2:ℚ) < 1-∑ p ∈ S, f p by linarith).trans_le
    ((product_lower S f h01).trans (prod_le_prod (fun p _ => sub_nonneg.mpr (h01 p).2) ratios))
  rw [prod_div_distrib,prod_pow_eq_pow_sum] at bound
  have result := (lt_div_iff₀ (by positivity)).mp bound
  have cast : (2:ℚ)^(∑ p ∈ S,w p) < 2 * ∏ p ∈ S, (p:ℚ) := by linarith
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  exact cast

-- The shifted-weight lemma and proof are due to @OortCloudd, under Apache 2.0.
-- https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.H1.R2.H2.R3.lean#L2471
theorem shifted_weight_le {p e : ℕ} (po : Odd p) :
    (p^e+1).factorization 2 ≤ (p+1).factorization 2 := by
  have one : 1 ≤ (p+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp
    (by obtain ⟨i,hi⟩ := po; omega)
  rcases Nat.even_or_odd' e with ⟨k,eq|eq⟩
  · have od := po.pow (n:=k)
    obtain ⟨j,hj⟩ := od
    have not4 : ¬4∣p^e+1 := by
      rw [eq,pow_mul',pow_two,hj]
      intro d; rcases d with ⟨t,ht⟩
      have h2 : 4*(j*j+j)+2=4*t := by nlinarith only [ht]
      omega
    have bound : (p^e+1).factorization 2<2 := by
      by_contra! high
      exact not4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p^e+1≠0)).mpr high)
    omega
  · have oddFactor (k : ℕ) : ∃t, p^(2*k+1)+1=(p+1)*(2*t+1) := by
      induction k with
      | zero => exact ⟨0,by simp⟩
      | succ k ih =>
        obtain ⟨t,ht⟩ := ih
        obtain ⟨j,hj⟩ := po
        refine ⟨t+p^(2*k+1)*j,?_⟩
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
        nlinarith only [ht,congrArg (fun x : ℕ => p^(2*k+1)*(p+1)*x) hj]
    obtain ⟨t,ht⟩ := oddFactor k
    rw [eq,ht,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*t+1),add_zero]


theorem divisor_budget (X : ℕ) (xp : 0 < X) (S : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ X) :
    2^(∑ p ∈ S, (p^(e p)+1).factorization 2) < 2*X := by
  have sub : S ⊆ X.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2.2,xp.ne'⟩
  have dvd := dvd_trans (Finset.prod_dvd_prod_of_subset S X.primeFactors id sub)
    (Nat.prod_primeFactors_dvd X)
  apply (power_budget S (fun p => (p^(e p)+1).factorization 2)
    (fun p hp => (h p hp).1.two_le) ?_).trans_le
    (Nat.mul_le_mul_left 2 (Nat.le_of_dvd xp dvd))
  intro p hp
  have wt := shifted_weight_le (e:=e p) ((h p hp).1.odd_of_ne_two (h p hp).2.1)
  exact (Nat.pow_le_pow_right (by decide) wt).trans (Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd ..))

/-- If all prime orders divide m, every shifted prime power together can
supply at most m factors of two. This allows many different orders. -/
theorem orders_dividing (m : ℕ) (mp : 0<m) (S : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ orderOf (2 : ZMod p) ∣ m) :
    (∑ p ∈ S, (p^(e p)+1).factorization 2) ≤ m := by
  have two := Nat.one_lt_two_pow mp.ne'
  have budget := divisor_budget (2^m-1) (by omega) S e (by
    intro p hp
    obtain ⟨pp,odd,order⟩ := h p hp
    refine ⟨pp,odd,?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2^m)]
    rw [orderOf_dvd_iff_pow_eq_one.mp order]
    simp)
  have next : 2^(∑ p ∈ S, (p^(e p)+1).factorization 2) < 2^(m+1) := by
    rw [pow_succ]; omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp next)

#print axioms power_budget
#print axioms divisor_budget
#print axioms orders_dividing
end Erdos1052.OrderBinaryBudget
