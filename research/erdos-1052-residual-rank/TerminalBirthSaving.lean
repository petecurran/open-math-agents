import MissingPredecessorMass

namespace Erdos1052.TerminalBirthSaving
open Finset Erdos1052.MissingPredecessorMass

/-- A one-vertex path pays its exact loss. Every other path may use the
geometric upper bound already proved for an ordinary path. -/
theorem loss {ι : Type*} [DecidableEq ι] (S : Finset ι) (head : ι → ℕ)
    (tail : ι → List ℕ) (large : ∀ i ∈ S, 1 < head i)
    (paths : ∀ i ∈ S, Path (head i) (tail i)) :
    1 - ∏ i ∈ S, reciprocal (head i :: tail i) ≤
      ∑ i ∈ S, (if tail i = [] then 1 else 2)/((head i : ℚ)+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s fresh ih =>
    have prior := ih (fun j hj => large j (mem_insert_of_mem hj))
      (fun j hj => paths j (mem_insert_of_mem hj))
    have single : 1 - reciprocal (head i :: tail i) ≤
        (if tail i = [] then 1 else 2)/((head i : ℚ)+1) := by
      by_cases done : tail i = []
      · simp only [done, if_true, reciprocal, mul_one]
        have positive : 0 < (head i : ℚ)+1 := by positivity
        field_simp
        linarith
      · simpa only [if_neg done] using
          path_loss (paths i (mem_insert_self ..)) (large i (mem_insert_self ..))
    have upper : (∏ j ∈ s, reciprocal (head j :: tail j)) ≤ 1 :=
      prod_le_one (fun j _ => (reciprocal_mem _).1) (fun j _ => (reciprocal_mem _).2)
    have cross := mul_nonneg (sub_nonneg.mpr (reciprocal_mem (head i :: tail i)).2)
      (sub_nonneg.mpr upper)
    rw [prod_insert fresh,sum_insert fresh]
    linarith

/-- The weight of the terminal first shift improves the previous size
bound by exactly one quarter. -/
theorem first_shift {d weight total : ℚ} (hd : 0 < d) (hw : weight ≤ 1/d)
    (paid : total ≤ 2*weight - 1/(2*d)) (needed : 2/(2^71) < total) :
    d < 3*2^69 := by
  have bound : total ≤ 3/(2*d) := by
    have eqn : 2*(1/d)-1/(2*d) = 3/(2*d) := by field_simp; ring
    linarith
  have positive : 0 < 2*d := by positivity
  have small := (lt_div_iff₀ positive).mp (needed.trans_le bound)
  norm_num at small ⊢
  linarith

end Erdos1052.TerminalBirthSaving

#print axioms Erdos1052.TerminalBirthSaving.loss
#print axioms Erdos1052.TerminalBirthSaving.first_shift
