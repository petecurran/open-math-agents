import Mathlib.Tactic

namespace Erdos1052.ForestWeightGap

/-- Cancelling all the internal child factors of a downward closed part of a forest. -/
theorem trimmed_ratio {s k d r z b : ℕ} (hd : 0 < d) (hr : 0 < r) (hz : 0 < z)
    (hk : 0 < k) :
    ((s * 2^b * k * z : ℕ) : ℚ) / ((k*d * r * z : ℕ) : ℚ) =
      (s * (2:ℚ)^b) / (d*r) := by
  push_cast
  field_simp

/-- A rational strictly below two with integer numerator N has a definite relative gap. -/
theorem numerator_gap {N D : ℕ} (hd : 0 < D) (lt : N < 2*D) :
    1 / ((N:ℚ)+1) ≤ 1 - (N:ℚ)/(2*D) := by
  have step : (N:ℚ)+1 ≤ 2*D := by exact_mod_cast (show N+1 ≤ 2*D by omega)
  have hn : 0 < (N:ℚ)+1 := by positivity
  have hD : 0 < 2*(D:ℚ) := by positivity
  apply (div_le_iff₀ hn).mpr
  field_simp [ne_of_gt hD]
  nlinarith [mul_nonneg (show 0 ≤ (N:ℚ) by positivity) (sub_nonneg.mpr step)]

/-- A simple ancestor is at least twice its child minus one. -/
inductive PathProduct : ℕ → ℚ → Prop
  | last (p : ℕ) (hp : 2 ≤ p) : PathProduct p (((p:ℚ)+1)/p)
  | step {p q : ℕ} {v : ℚ} (hp : 2 ≤ p) (link : 2*p ≤ q+1)
      (rest : PathProduct q v) : PathProduct p ((((p:ℚ)+1)/p)*v)

/-- Exact product ceiling, independent of the path length and the other children. -/
theorem path_upper {p : ℕ} {v : ℚ} (path : PathProduct p v) :
    v ≤ ((p:ℚ)+1)/(p-1) := by
  induction path with
  | last p hp =>
    have h : 1 < (p:ℚ) := by exact_mod_cast (show 1 < p by omega)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  | @step p q v hp link _ ih =>
    have h : 1 < (p:ℚ) := by exact_mod_cast (show 1 < p by omega)
    have qpos : 1 < (q:ℚ) := by exact_mod_cast (show 1 < q by omega)
    have linked : 2*(p:ℚ) ≤ q+1 := by exact_mod_cast link
    have ceiling : ((q:ℚ)+1)/(q-1) ≤ (p:ℚ)/(p-1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have w : 0 ≤ ((p:ℚ)+1)/p := by positivity
    calc
      _ ≤ (((p:ℚ)+1)/p)*(p/(p-1)) := mul_le_mul_of_nonneg_left (ih.trans ceiling) w
      _ = _ := by field_simp

/-- Iterating a bound on the next largest weight in terms of all the others. -/
theorem ordered_tail (r : ℕ → ℕ) (L k : ℕ) (step : ∀ i < k, r (i+1) ≤ 2*r i + L) :
    r k + L ≤ 2^k*(r 0 + L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have old := ih (fun i hi => step i (by omega))
    have latest := step k (by omega)
    rw [pow_succ]
    nlinarith

/-- From the integer gap and a reciprocal tail estimate to a bound on the marked weight. -/
theorem dyadic_threshold {x N k : ℕ} (hx : 0<x)
    (gap : 1/((N:ℚ)+1) ≤ (2*(k+1):ℕ)/(x:ℚ)) :
    x ≤ 2*(k+1)*(N+1) := by
  have pos : 0 < (N:ℚ)+1 := by positivity
  have h := (div_le_div_iff₀ pos (show (0:ℚ)<x by exact_mod_cast hx)).mp gap
  simp only [one_mul] at h
  exact_mod_cast h

/-- Keep the coefficient and loss explicit when passing from a child to its supplier. -/
theorem extend_shape {r c b p q k : ℕ} (shape : r+c=b*p) (loss : c<b)
    (edge : q+1=k*r) (hk : 2≤k) :
    q+(k*c+1)=(k*b)*p ∧ k*c+1<k*b := by
  constructor
  · calc
      _ = k*r+k*c := by omega
      _ = k*(r+c) := by ring
      _ = _ := by rw [shape]; ring
  · have gap := Nat.mul_le_mul_left k (show c+1≤b by omega)
    nlinarith

/-- The valuation along a path and the magnitude of its lowest prime share the binary budget. -/
theorem seed_path_cut {a h p b c w r : ℕ} (supplied : w*r=2^a+1)
    (shape : r+c=b*p) (loss : c<b) (wp : 0<w) (hp : 1<p)
    (dyadic : 2^h ∣ b*(p+1)) :
    2^(min a h)*(p-1) ≤ 2^(a+1) := by
  let t := min a h
  have da : 2^t ∣ 2^a := pow_dvd_pow 2 (min_le_left _ _)
  have dh : 2^t ∣ 2^h := pow_dvd_pow 2 (min_le_right _ _)
  have dd : 2^t ∣ w*(b*(p+1)) := dvd_mul_of_dvd_right (dh.trans dyadic) _
  have eq : w*(b*(p+1)) = 2^a+(w*(b+c)+1) := by
    calc
      _ = w*(r+c+b) := by rw [shape]; ring
      _ = w*r + w*(b+c) := by ring
      _ = _ := by rw [supplied]; omega
  rw [eq] at dd
  have cut := Nat.le_of_dvd (show 0<w*(b+c)+1 by omega) ((Nat.dvd_add_right da).mp dd)
  have lc := Nat.mul_le_mul_left w (show c+1 ≤ b by omega)
  have bound : 2^t ≤ 2*(w*b) := by nlinarith
  have sub : p-1+1=p := by omega
  have bottom : b*(p-1)+1 ≤ r := by
    have distribute : b*p=b*(p-1)+b := by
      calc
        b*p = b*(p-1+1) := congrArg (b*·) sub.symm
        _ = _ := by ring
    omega
  have ub := Nat.mul_le_mul_left w bottom
  have overall : w*b*(p-1) ≤ 2^a := by nlinarith
  calc
    _ ≤ (2*(w*b))*(p-1) := Nat.mul_le_mul_right _ bound
    _ = 2*(w*b*(p-1)) := by ring
    _ ≤ 2*(2^a) := Nat.mul_le_mul_left 2 overall
    _ = _ := by rw [pow_succ]; ring

end Erdos1052.ForestWeightGap

#print axioms Erdos1052.ForestWeightGap.trimmed_ratio
#print axioms Erdos1052.ForestWeightGap.numerator_gap
#print axioms Erdos1052.ForestWeightGap.path_upper
#print axioms Erdos1052.ForestWeightGap.ordered_tail
#print axioms Erdos1052.ForestWeightGap.dyadic_threshold

#print axioms Erdos1052.ForestWeightGap.extend_shape
#print axioms Erdos1052.ForestWeightGap.seed_path_cut
