import OrderPacketDecay
import Mathlib.Data.Nat.Pairing

/-! Finiteness when odd prime orders admit boundedly many geometric progressions.
The length cap is an arbitrary function of the progression parameters. -/
namespace Erdos1052.GeometricOrderFiniteness
open Finset OrderPacketDecay

def Fits (F : ℕ → ℕ → ℕ) (b p : ℕ) : Prop :=
  let (A,l) := Nat.unpair b
  p.Prime ∧ 0<A ∧ 1<l ∧ ∃ j < F A l, orderOf (2 : ZMod p) = A*l^(j+1)

def top (F : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let (A,l) := Nat.unpair b
  2^(A*l^(F A l))

theorem upper (F : ℕ → ℕ → ℕ) (b p : ℕ) (h : Fits F b p) : p ≤ top F b := by
  obtain ⟨A,l,coords⟩ : ∃ A l, Nat.unpair b=(A,l) := ⟨_,_,rfl⟩
  simp only [Fits,coords] at h
  obtain ⟨pp,ap,lp,j,jt,ord⟩ := h
  let m := A*l^(j+1)
  have mp : 0 < m := by dsimp [m]; positivity
  have gt := Nat.one_lt_two_pow mp.ne'
  have dvd : p ∣ 2^m-1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (by omega : 1≤2^m)]
    rw [show m=orderOf (2 : ZMod p) from ord.symm,pow_orderOf_eq_one]
    simp
  have limit : m ≤ A*l^(F A l) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) jt)
  simp only [top,coords]
  exact (Nat.le_of_dvd (by omega : 0 < 2^m-1) dvd).trans
    ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) limit))

theorem light (F : ℕ → ℕ → ℕ) (η : ℚ) (ep : 0 < η) :
    ∃ D : ℕ, 0<D ∧ ∀ b, D ≤ b → ∀ S : Finset ℕ, (∀ p ∈ S, Fits F b p) →
      (∑ p ∈ S, (1:ℚ)/p) ≤ η := by
  obtain ⟨N,hn⟩ := exists_nat_gt (2/η)
  have np : (0:ℚ)<N := (by positivity : (0:ℚ)<2/η).trans hn
  have close : (2:ℚ) ≤ η*N := by
    have h := (div_lt_iff₀ ep).mp hn
    linarith
  let cut := (3*N+3)^2
  refine ⟨(cut+1)^2,by positivity,?_⟩
  intro b big S fits
  obtain ⟨A,l,coords⟩ : ∃ A l, Nat.unpair b=(A,l) := ⟨_,_,rfl⟩
  have code : Nat.pair A l=b := by simpa [coords] using Nat.pair_unpair b
  by_cases empty : S.Nonempty
  · obtain ⟨p,mem⟩ := empty
    have data (q : ℕ) (hq : q∈S) : q.Prime ∧ 0<A ∧ 1<l ∧
        ∃ j < F A l, orderOf (2 : ZMod q) = A*l^(j+1) := by simpa [Fits,coords] using fits q hq
    obtain ⟨_,ap,lp,_⟩ := data p mem
    have naturalBound : cut ≤ max A l := by
      by_contra! small
      have strict := Nat.pair_lt_max_add_one_sq A l
      have step : (max A l+1)^2 ≤ (cut+1)^2 := Nat.pow_le_pow_left (by omega) _
      omega
    have ma : 1 ≤ Real.sqrt (A:ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast ap)
    have ml : (4/3:ℝ) ≤ Real.sqrt (l:ℝ) := Real.le_sqrt_of_sq_le (by
      have cast : (2:ℝ) ≤ l := by exact_mod_cast lp
      norm_num
      linarith)
    have natReal (x : ℕ) (hx : cut ≤ x) : 3*(N:ℝ)+3 ≤ Real.sqrt (x:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast hx
    have denom : (N:ℝ) ≤ Real.sqrt A*(Real.sqrt l-1) := by
      rcases le_max_iff.mp naturalBound with h|h
      · have left := natReal A h
        nlinarith [mul_le_mul_of_nonneg_left (show (1/3:ℝ) ≤ Real.sqrt l-1 by linarith) (Real.sqrt_nonneg A)]
      · have right := natReal l h
        nlinarith [mul_le_mul_of_nonneg_right ma (show 0≤Real.sqrt l-1 by linarith)]
    have claim := geometric A l (F A l) ap lp S (fun q hq => (data q hq).1)
      (fun q hq => (data q hq).2.2.2)
    have npr : (0:ℝ)<N := by exact_mod_cast np
    have epr : (0:ℝ)<η := by exact_mod_cast ep
    have cr : (2:ℝ) ≤ (η:ℝ)*N := by exact_mod_cast close
    rw [div_div] at claim
    have goalReal : (∑ p ∈ S, (p:ℝ)⁻¹) ≤ (η:ℝ) :=
      claim.trans ((div_le_iff₀ (npr.trans_le denom)).mpr
        (cr.trans (mul_le_mul_of_nonneg_left denom epr.le)))
    have lifted : (((∑ p ∈ S, (1:ℚ)/p) : ℚ) : ℝ) ≤ (η:ℝ) := by push_cast; simpa using goalReal
    exact_mod_cast lifted
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty,ep.le]

#print axioms light
end Erdos1052.GeometricOrderFiniteness
