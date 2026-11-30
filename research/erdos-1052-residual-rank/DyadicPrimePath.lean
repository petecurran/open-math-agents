import FriendlyBlocks

/-! An odd composite inevitably occurs among the upper dyadic approximations
of a fixed positive rational with odd denominator. -/
namespace Erdos1052.DyadicPrimePath

def digitValue (A D k : ℕ) := A*2^k/D+1

theorem cell {A D k : ℕ} (dp : 0 < D) :
    A*2^k < D*digitValue A D k ∧ D*digitValue A D k ≤ A*2^k+D := by
  have rem := Nat.mod_lt (A*2^k) dp
  have div := Nat.mod_add_div (A*2^k) D
  unfold digitValue
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem cell_unique {x D w z : ℕ} (_dp : 0 < D)
    (wlo : x < D*w) (whi : D*w ≤ x+D)
    (zlo : x < D*z) (zhi : D*z ≤ x+D) : w=z := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h := Nat.mul_le_mul_left D (show w+1 ≤ z by omega)
    rw [Nat.mul_add,Nat.mul_one] at h; omega
  · have h := Nat.mul_le_mul_left D (show z+1 ≤ w by omega)
    rw [Nat.mul_add,Nat.mul_one] at h; omega

private theorem even_doubles {A D k : ℕ} (dp : 0 < D)
    (even : Even (digitValue A D (k+1))) : digitValue A D (k+1)=2*digitValue A D k := by
  obtain ⟨u,hu⟩ := even
  have ⟨lo,hi⟩ := cell (A:=A) (k:=k+1) dp
  rw [pow_succ,hu] at lo hi
  have lo' : A*2^k < D*u := by nlinarith only [lo]
  have hi' : D*u ≤ A*2^k+D := by nlinarith only [hi,Nat.zero_le D]
  have ⟨a,b⟩ := cell (A:=A) (k:=k) dp
  have eq := cell_unique dp lo' hi' a b
  omega

theorem odd_after (A D j : ℕ) (dp : 0 < D) : ∃ k, j < k ∧ Odd (digitValue A D k) := by
  by_contra! never
  have grow (h : ℕ) : digitValue A D (j+h)=2^h*digitValue A D j := by
    induction h with
    | zero => simp
    | succ h ih =>
      have ev := Nat.not_odd_iff_even.mp (never (j+h+1) (by omega))
      rw [show j+(h+1)=j+h+1 by omega,even_doubles dp ev,ih,pow_succ]
      ring
  obtain ⟨lo,_⟩ := cell (A:=A) (k:=j) dp
  obtain ⟨_,hi⟩ := cell (A:=A) (k:=j+D) dp
  rw [grow D,pow_add] at hi
  have mul := Nat.mul_le_mul_left (2^D) (show A*2^j+1 ≤ D*digitValue A D j by omega)
  have large : D < 2^D := Nat.lt_two_pow_self
  nlinarith only [mul,hi,large]

/-- No positive rational A/D with odd denominator has exclusively prime
odd upper approximations. An explicit period reproduces one odd value as a
proper divisor of a later odd value. -/
theorem odd_composite (A D : ℕ) (ap : 0 < A) (dp : 0 < D) (od : Odd D) :
    ∃ k : ℕ, 0 < k ∧ Odd (digitValue A D k) ∧ ¬ (digitValue A D k).Prime := by
  obtain ⟨j,large,odd⟩ := odd_after A D (D+1) dp
  let w := digitValue A D j
  have twoD : 2*D < 2^j := by
    have one : D < 2^D := Nat.lt_two_pow_self
    have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show D+1 ≤ j by omega)
    rw [pow_succ] at two; omega
  have count : A*2^j < D*w := (cell (A:=A) (k:=j) dp).1
  have wb : 1 < w := by
    have bound := Nat.le_mul_of_pos_left (2^j) ap
    by_contra! bad
    have small := Nat.mul_le_mul_left D bad
    omega
  have cop : Nat.Coprime 2 (D*w) := (od.mul (show Odd w from odd)).coprime_two_left
  let t := (D*w).totient
  have tp : 0 < t := Nat.totient_pos.mpr (Nat.mul_pos dp (by omega))
  have mp : 2^t ≡ 1 [MOD D*w] := Nat.ModEq.pow_totient cop
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_two_pow)).mp mp.symm
  have vp : 0 < v := by
    have two : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) tp
    by_contra! z; simp [show v=0 by omega] at hv; omega
  let u := A*2^(j-1)*v
  have up : 0 < u := by dsimp [u]; positivity
  have pw : 2^j=2^(j-1)*2 := by
    conv_lhs => rw [show j=(j-1)+1 by omega,pow_succ]
  have shift : digitValue A D (j+t)=w+2*w*u := by
    have eq : A*2^(j+t)=A*2^j+D*(2*w*u) := by
      rw [pow_add,hv]; dsimp [u]; rw [pw]; ring
    change A*2^(j+t)/D+1=w+2*w*u
    rw [eq,Nat.add_mul_div_left _ _ dp,show w=A*2^j/D+1 from rfl]
    ring
  refine ⟨j+t,by omega,?_,?_⟩
  · rw [shift]; obtain ⟨z,hz⟩ := odd
    exact ⟨z+w*u,by change w=2*z+1 at hz; nlinarith only [hz]⟩
  · rw [shift]
    have fac : w+2*w*u=w*(1+2*u) := by ring
    rw [fac,Nat.prime_mul_iff]
    omega

#print axioms odd_composite
end Erdos1052.DyadicPrimePath
