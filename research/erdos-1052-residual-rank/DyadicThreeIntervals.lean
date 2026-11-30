import Mathlib.Tactic

/-! An exact kernel check of all dyadic exceptional-component intervals
in the mass estimate after three arbitrary deletions. Pairs store the full
component and its prime base, so repeated bases are never used twice. -/
namespace Erdos1052.DyadicThreeIntervals

def options : List (ℕ × ℕ) :=
  [(13,13),(19,19),(31,31),(37,37),(43,43),(61,61),(67,67),(73,73),
   (79,79),(97,97),(103,103),(109,109),(121,11),(127,127),(139,139),
   (151,151),(157,157),(163,163),(169,13),(181,181),(193,193),(199,199)]

def F (z : ℕ) : ℚ := 1+1/(z:ℚ)
def core (x y : ℕ) : ℚ := F 3*F 5*F 7*F x*F y
def errorFactor : ℚ := (10000/9999)*(4000/3999)
def misses (lo hi : ℚ) : Prop := 2≤lo ∨ hi<8192/4097
instance (lo hi : ℚ) : Decidable (misses lo hi) := by unfold misses;infer_instance

theorem listed {p e : ℕ} (pp : p.Prime) (big : 7<p) (ep : 0<e)
    (small : p^e<200) (outside : ¬p ∣ 2^256-1) (parity : p%3≠2 ∨ e%2=0) :
    (p^e,p) ∈ options := by
  have base : p<200 := (Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self _ ep.ne')).trans_lt small
  have power : e<3 := by
    by_contra! large
    have first := Nat.pow_le_pow_right pp.pos large
    have second := Nat.pow_le_pow_left (by omega : 8≤p) 3
    norm_num at second
    omega
  have table : ∀ i : Fin 200, ∀ j : Fin 3, let p := i.val; let e := j.val;
      (p.Prime ∧ 7<p ∧ 0<e ∧ p^e<200 ∧ ¬p ∣ 2^256-1 ∧ (p%3≠2 ∨ e%2=0)) → (p^e,p)∈options := by decide +kernel
  exact table ⟨p,base⟩ ⟨e,power⟩ ⟨pp,big,ep,small,outside,parity⟩

theorem intervals : ∀ u ∈ options, ∀ v ∈ options, u.2≠v.2 →
    misses (core u.1 v.1*F (17^2)) (core u.1 v.1*F (17^2)*errorFactor) ∧
    misses (core u.1 v.1) (core u.1 v.1*F (17^4)*errorFactor) := by decide +kernel

#print axioms listed
#print axioms intervals
end Erdos1052.DyadicThreeIntervals
