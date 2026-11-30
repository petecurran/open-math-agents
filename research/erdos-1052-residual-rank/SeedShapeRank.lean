import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos1052.SeedShapeRank

theorem shape {q x t d : ℕ} (first : q+1=4*x) (last : x+1=2^t*d) :
    q+5=2^(t+2)*d := by rw [pow_add]; nlinarith

def term (d J i j : ℕ) := 2^i * 5^j * d^(J-j)

theorem term_injective {d J i j u v : ℕ} (hd : 0<d) (div : 3 ∣ d)
    (hj : j ≤ J) (hv : v ≤ J) (h : term d J i j = term d J u v) :
    i=u ∧ j=v := by
  have valuation (b c : ℕ) : padicValNat 3 (term d J b c) =
      (J-c)*padicValNat 3 d := by
    unfold term
    rw [padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity)]
    simp [padicValNat.pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣2),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣5)]
  have e := congrArg (padicValNat 3) h
  rw [valuation, valuation] at e
  have pos := one_le_padicValNat_of_dvd hd.ne' div
  have same := Nat.eq_of_mul_eq_mul_right (by omega : 0 < padicValNat 3 d) e
  have eqj : j=v := by omega
  subst v
  unfold term at h
  have h1 := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < d^(J-j)) h
  have h2 := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 5^j) h1
  exact ⟨(Nat.pow_right_injective (by decide : 2 ≤ 2)) h2, rfl⟩

theorem term_bound (d I J i j : ℕ) (hi : i ≤ I) (hj : j ≤ J) :
    term d J i j ≤ 2^I*(max 5 d)^J := by
  unfold term
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
  calc
    5^j*d^(J-j) ≤ (max 5 d)^j*(max 5 d)^(J-j) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)
    _ = _ := by rw [←pow_add]; congr 1; omega

theorem rectangle_bound {q d s I J R : ℕ} (hd : 0<d) (div : 3 ∣ d)
    (rel : (2 : ZMod q)^s*(d : ZMod q)=5)
    (ord : orderOf (2 : ZMod q) = R) (positive : 0<R)
    (large : R < (I+1)*(J+1)) : q ≤ 2^I*(max 5 d)^J := by
  by_contra! small
  let idx (z : Fin (I+1) × Fin (J+1)) : Fin R :=
    ⟨(z.1.val+s*z.2.val)%R, Nat.mod_lt _ positive⟩
  obtain ⟨u,v,neq,e⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simpa using large)
  have ee := congrArg Fin.val e
  change (u.1.val+s*u.2.val)%R = (v.1.val+s*v.2.val)%R at ee
  rw [←ord] at ee
  have pw := congrArg (fun n : ℕ => (2 : ZMod q)^n) ee
  simp only [pow_mod_orderOf] at pw
  have scale (i j : ℕ) (hj : j ≤ J) :
      ((term d J i j : ℕ) : ZMod q) = (2 : ZMod q)^(i+s*j)*(d : ZMod q)^J := by
    unfold term
    push_cast
    rw [←rel, mul_pow, ←pow_mul, pow_add, show J = j+(J-j) by omega]
    simp only [Nat.add_sub_cancel_left, pow_add]
    ring
  have rhs := congrArg (fun z : ZMod q => z*(d : ZMod q)^J) pw
  rw [←scale _ _ (by omega : u.2.val ≤ J), ←scale _ _ (by omega : v.2.val ≤ J)] at rhs
  have eqn := (ZMod.natCast_eq_natCast_iff _ _ _).mp rhs
  change term d J u.1.val u.2.val % q = term d J v.1.val v.2.val % q at eqn
  have lt (z : Fin (I+1) × Fin (J+1)) : term d J z.1.val z.2.val < q :=
    lt_of_le_of_lt (term_bound _ _ _ _ _ (by omega) (by omega)) small
  rw [Nat.mod_eq_of_lt (lt u), Nat.mod_eq_of_lt (lt v)] at eqn
  obtain ⟨hi,hj⟩ := term_injective hd div (by omega) (by omega) eqn
  exact neq (Prod.ext (Fin.ext hi) (Fin.ext hj))

end Erdos1052.SeedShapeRank

#print axioms Erdos1052.SeedShapeRank.shape
#print axioms Erdos1052.SeedShapeRank.term_injective
#print axioms Erdos1052.SeedShapeRank.term_bound
#print axioms Erdos1052.SeedShapeRank.rectangle_bound
