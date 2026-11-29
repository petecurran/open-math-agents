import Mathlib

namespace Erdos1052.SuccessorHeight

/-- Follow odd prime divisors of successive increments. The proof only needs
the proper cofactor to be at least two, so it also covers composite entries. -/
inductive Chain (x : ℕ) : ℕ → Prop where
  | start : Chain x x
  | step {y z m : ℕ} : Chain x y → 2 ≤ m → y + 1 = m * z → Chain x z

theorem affine {x q : ℕ} (h : Chain x q) :
    ∃ M S : ℕ, 0 < M ∧ S < M ∧ x + S = M * q := by
  induction h with
  | start => exact ⟨1, 0, by decide, by decide, by simp⟩
  | @step y z m _ hm hy ih =>
    obtain ⟨M,S,hM,hS,he⟩ := ih
    refine ⟨M*m, S+M, Nat.mul_pos hM (by omega), ?_, ?_⟩
    · have hle := Nat.mul_le_mul_left M hm
      omega
    · calc
        x+(S+M) = (x+S)+M := by omega
        _ = M*(y+1) := by rw [he]; ring
        _ = (M*m)*z := by rw [hy]; ring

/-- Any common divisor of the final increment and B-1 is small compared with
the final entry itself. The estimate does not depend on the number of steps. -/
theorem height {B x q D : ℕ} (hB : 0 < B) (hx : x ∣ B)
    (hc : Chain x q) (hq : 2 ≤ q) (hd : D ∣ B-1) (he : D ∣ q+1) :
    D*(q-1) < 2*B := by
  obtain ⟨c,hx⟩ := hx
  have hcpos : 0<c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx; omega
  obtain ⟨M,S,hM,hS,ha⟩ := affine hc
  have hmul : c*M*(q+1)=(B-1)+(c*(M+S)+1) := by
    have ht : c*(M*q)=B+c*S := by rw [← ha,hx]; ring
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ B)]
  have hdiv : D ∣ c*(M+S)+1 := by
    apply (Nat.dvd_add_right hd).mp
    rw [← hmul]
    exact dvd_mul_of_dvd_right he _
  have hcm := Nat.mul_lt_mul_of_pos_left hS hcpos
  have hupper : D ≤ 2*(c*M) := by
    have h := Nat.le_of_dvd (by positivity : 0<c*(M+S)+1) hdiv
    rw [Nat.mul_add] at h
    omega
  have hq1 : q-1+1=q := by omega
  have hshift : M*(q-1)+M=M*q := by
    calc
      M*(q-1)+M = M*(q-1+1) := by ring
      _ = M*q := by rw [hq1]
  have hsmall : M*(q-1)<x := by omega
  calc
    D*(q-1) ≤ (2*(c*M))*(q-1) := Nat.mul_le_mul_right _ hupper
    _ = 2*(c*(M*(q-1))) := by ring
    _ < 2*(c*x) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsmall hcpos) (by decide)
    _ = 2*B := by rw [hx]; ring

theorem endpoint_le {x q : ℕ} (h : Chain x q) : q ≤ x := by
  induction h with
  | start => exact le_rfl
  | @step y z m _ hm hy ih =>
    have h := Nat.mul_le_mul_right z hm
    omega

/-- At any depth below a divisor of 2^a+1, an increment containing 2^u
with u at least three forces 2u at most a+1. -/
theorem dyadic {a x q u : ℕ} (ha : 2 ≤ a) (hu : 3 ≤ u) (hq : 2 ≤ q)
    (hx : x ∣ 2^a+1) (hc : Chain x q) (hd : 2^u ∣ q+1) :
    2*u ≤ a+1 := by
  have hD := Nat.le_of_dvd (by omega : 0<q+1) hd
  have hT : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) ha
  have h8 : 8 ≤ 2^u := Nat.pow_le_pow_right (by decide : 0<2) hu
  have hqle := (endpoint_le hc).trans (Nat.le_of_dvd (by positivity) hx)
  have hua : u≤a := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤u by omega)
    rw [pow_succ] at this
    omega
  have hdiv : 2^u ∣ (2^a+1)-1 := by simpa using Nat.pow_dvd_pow 2 hua
  have hh := height (by positivity) hx hc hq hdiv hd
  by_contra! hbig
  have hsq := Nat.pow_le_pow_right (by decide : 0<2) (show a+2≤u+u by omega)
  rw [pow_add, pow_add] at hsq
  have hprod := Nat.mul_le_mul_left (2^u) hD
  have hone : q-1+1=q := by omega
  have hrewrite : 2^u*(q+1)=2^u*(q-1)+2*(2^u) := by
    nth_rewrite 1 [← hone]
    ring
  rw [hrewrite] at hprod
  nlinarith [Nat.mul_le_mul_left (2^u) h8]

end Erdos1052.SuccessorHeight

#print axioms Erdos1052.SuccessorHeight.height
#print axioms Erdos1052.SuccessorHeight.dyadic
