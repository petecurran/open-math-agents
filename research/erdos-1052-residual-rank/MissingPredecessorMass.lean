import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Reciprocal abundancy loss for finite families of increasing dyadic paths. -/

namespace Erdos1052.MissingPredecessorMass
open Finset

/-- The reciprocal of the unitary abundancy carried by a list of components. -/
def reciprocal : List ℕ → ℚ
  | [] => 1
  | q :: rest => (q : ℚ) / (q + 1) * reciprocal rest

/-- The tail of a path whose next component is at least twice its predecessor minus one. -/
inductive Path : ℕ → List ℕ → Prop
  | stop (x : ℕ) : Path x []
  | step {x y : ℕ} {tail : List ℕ} (grow : 2*x ≤ y+1) (next : Path y tail) :
      Path x (y :: tail)

theorem reciprocal_mem (t : List ℕ) : 0 ≤ reciprocal t ∧ reciprocal t ≤ 1 := by
  induction t with
  | nil => norm_num [reciprocal]
  | cons q t ih =>
    have q0 : 0 ≤ (q : ℚ) / (q+1) := by positivity
    have q1 : (q : ℚ) / (q+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact ⟨mul_nonneg q0 ih.1, (mul_le_mul_of_nonneg_left ih.2 q0).trans (by simpa using q1)⟩

theorem tail_lower {x : ℕ} {t : List ℕ} (path : Path x t) (hx : 1 < x) :
    ((x : ℚ)-1)/x ≤ reciprocal t := by
  induction path with
  | stop x =>
    change ((x : ℚ)-1)/x ≤ 1
    exact (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt hx)).mpr (by linarith)
  | @step x y tail grow next ih =>
    have hy : 1 < y := by omega
    have xp : (0 : ℚ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
    have yp : (0 : ℚ) < y := by exact_mod_cast Nat.zero_lt_of_lt hy
    have growth : 2*(x : ℚ) ≤ y+1 := by exact_mod_cast grow
    have denom : (0 : ℚ) < y+1 := by positivity
    change ((x : ℚ)-1)/x ≤ (y : ℚ)/(y+1)*reciprocal tail
    calc
      _ ≤ ((y : ℚ)-1)/(y+1) := by
        apply (div_le_div_iff₀ xp denom).mpr
        nlinarith
      _ = (y : ℚ)/(y+1)*(((y:ℚ)-1)/y) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hy) (by positivity)

theorem path_loss {x : ℕ} {t : List ℕ} (path : Path x t) (hx : 1 < x) :
    1 - reciprocal (x :: t) ≤ 2/((x : ℚ)+1) := by
  have xp : (0 : ℚ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have h := mul_le_mul_of_nonneg_left (tail_lower path hx)
    (by positivity : 0 ≤ (x:ℚ)/(x+1))
  change 1-(x:ℚ)/(x+1)*reciprocal t ≤ 2/((x:ℚ)+1)
  have id : (x:ℚ)/(x+1)*(((x:ℚ)-1)/x) = 1-2/((x:ℚ)+1) := by field_simp; ring
  linarith

private theorem product_loss {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (bounds : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1-(∏ i ∈ s, f i) ≤ ∑ i ∈ s, (1-f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s fresh ih =>
    have prior : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi => bounds i (mem_insert_of_mem hi)
    have upper : (∏ i ∈ s, f i) ≤ 1 :=
      prod_le_one (fun i hi => (prior i hi).1) (fun i hi => (prior i hi).2)
    have term := (bounds a (mem_insert_self ..)).2
    have cross := mul_nonneg (sub_nonneg.mpr term) (sub_nonneg.mpr upper)
    rw [prod_insert fresh, sum_insert fresh]
    linarith [ih prior]

private theorem geometric (N : ℕ) :
    (∑ k ∈ range N, (1/2:ℚ)^k) + 2*(1/2:ℚ)^N = 2 := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [sum_range_succ,pow_succ]; linarith

/-- Keep the actual first vertex of every removed path in the reciprocal budget. -/
theorem actual_birth_loss {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (head : ι → ℕ) (tail : ι → List ℕ) (large : ∀ i ∈ S, 1 < head i)
    (paths : ∀ i ∈ S, Path (head i) (tail i)) :
    1-(∏ i ∈ S, reciprocal (head i :: tail i)) ≤
      2 * ∑ i ∈ S, 1/((head i : ℚ)+1) := by
  rw [mul_sum]
  apply (product_loss S (fun i => reciprocal (head i :: tail i))
    (fun i _ => reciprocal_mem _)).trans
  apply sum_le_sum
  intro i hi
  simpa only [mul_one_div] using path_loss (paths i hi) (large i hi)

theorem birth_weights (K : Finset ℕ) (pos : ∀ k ∈ K, 0 < k) :
    (∑ k ∈ K, (1/2:ℚ)^k) ≤ 1 := by
  let N := K.sup id + 1
  have sub : insert 0 K ⊆ range N := by
    intro k hk
    rcases mem_insert.mp hk with e|mem
    · subst k; exact mem_range.mpr (Nat.succ_pos _)
    · have h : k ≤ K.sup id := le_sup (f:=id) mem
      exact mem_range.mpr (by dsimp [N]; omega)
  have bound := sum_le_sum_of_subset_of_nonneg sub (f:=fun k => (1/2:ℚ)^k)
    (fun _ _ _ => by positivity)
  have zero : 0 ∉ K := fun h => (Nat.lt_irrefl 0) (pos 0 h)
  rw [sum_insert zero,pow_zero] at bound
  have geo := geometric N
  linarith [show (0:ℚ) ≤ (1/2:ℚ)^N by positivity]

/-- Loss from all paths through a finite set of distinct odd registers, independent of
the number of positive birth exponents, and with no bound on the later path lengths. -/
theorem distinct_register_loss (D : Finset ℕ) (K : ℕ → Finset ℕ)
    (head : ℕ → ℕ → ℕ) (tail : ℕ → ℕ → List ℕ)
    (dp : ∀ d ∈ D, 0 < d) (kp : ∀ d ∈ D, ∀ k ∈ K d, 0 < k)
    (large : ∀ d ∈ D, ∀ k ∈ K d, 1 < head d k)
    (birth : ∀ d ∈ D, ∀ k ∈ K d, head d k + 1 = 2^k*d)
    (paths : ∀ d ∈ D, ∀ k ∈ K d, Path (head d k) (tail d k)) :
    1-(∏ d ∈ D, ∏ k ∈ K d, reciprocal (head d k :: tail d k)) ≤ ∑ d ∈ D, 2/(d:ℚ) := by
  let f := fun d k => reciprocal (head d k :: tail d k)
  have within (d k : ℕ) : 0 ≤ f d k ∧ f d k ≤ 1 := reciprocal_mem _
  apply (product_loss D (fun d => ∏ k ∈ K d, f d k) ?_).trans
  · apply sum_le_sum
    intro d hd
    apply (product_loss (K d) (f d) (fun k _ => within d k)).trans
    have positive : (0:ℚ) < d := by exact_mod_cast dp d hd
    calc
      _ ≤ ∑ k ∈ K d, (2/(d:ℚ))*(1/2:ℚ)^k := by
        apply sum_le_sum
        intro k hk
        have headEq : (head d k : ℚ)+1 = (2:ℚ)^k*d := by exact_mod_cast birth d hd k hk
        have loss := path_loss (paths d hd k hk) (large d hd k hk)
        dsimp [f]
        rw [headEq] at loss
        apply loss.trans_eq
        rw [div_pow,one_pow]
        field_simp
      _ = (2/(d:ℚ))*(∑ k ∈ K d, (1/2:ℚ)^k) := (mul_sum ..).symm
      _ ≤ _ := by
        have nn : 0 ≤ 2/(d:ℚ) := by positivity
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (birth_weights (K d) (kp d hd)) nn
  · intro d _
    exact ⟨prod_nonneg (fun k _ => (within d k).1),
      prod_le_one (fun k _ => (within d k).1) (fun k _ => (within d k).2)⟩

/-- Removing an additional suffix costs at most two divided by one plus its first vertex. -/
theorem cut_one {P H : ℚ} (upper : P ≤ 1) (paid : 1-P ≤ 2*H)
    {x : ℕ} {t : List ℕ} (path : Path x t) (hx : 1 < x) :
    1-P*reciprocal (x::t) ≤ 2*(H+1/((x:ℚ)+1)) := by
  have cost := path_loss path hx
  have cross := mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr (reciprocal_mem (x::t)).2)
  rw [show 2/((x:ℚ)+1) = 2*(1/((x:ℚ)+1)) by ring] at cost
  linarith only [cross,paid,cost]

/-- Total dyadic cost along a retained path, including its first edge. -/
inductive Trace (r : ℕ) : ℕ → ℕ → Prop
  | start : Trace r r 0
  | step {x y s k : ℕ} (prev : Trace r x s) (shift : y+1 = x*2^k) :
      Trace r y (s+k)

theorem vertex_bound {r x s : ℕ} (trace : Trace r x s) : x ≤ r*2^s := by
  induction trace with
  | start => simp
  | @step x y s k prev shift ih =>
    have budget := Nat.mul_le_mul_right (2^k) ih
    rw [pow_add, ←Nat.mul_assoc]
    omega

theorem cutoff_76 {r x s a : ℕ} (trace : Trace r x s)
    (root : r ≤ 3) (budget : s ≤ a) (small : a ≤ 74) : x < 2^76 := by
  have powBound := Nat.pow_le_pow_right (by decide : 0 < 2) (budget.trans small)
  exact (vertex_bound trace).trans_lt ((Nat.mul_le_mul root powBound).trans_lt (by decide))

#print axioms path_loss
#print axioms actual_birth_loss
#print axioms distinct_register_loss
#print axioms cut_one
#print axioms cutoff_76
end Erdos1052.MissingPredecessorMass
