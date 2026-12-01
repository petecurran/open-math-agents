import Mathlib.Tactic

namespace Erdos1052.NormalizedForestRoots

/-- Recover the product of the two normalized roots from their abundances. -/
theorem two_root_product {P Q x y b d C m s : ℚ}
    (pos : 0<P) (qpos : 0<Q) (mx : 0<m) (xx : 0<x) (yy : 0<y)
    (balance : s*(C/m)*(x*b/P)*(y*d/Q)=2) :
    (P/x)*(Q/y)=(C*b*d/(2*m))*s := by
  field_simp at balance ⊢
  linear_combination -balance

/-- A common total binary weight and a prescribed root difference give a square. -/
theorem discriminant {P Q X delta N v : ℤ}
    (gap : Q-P=delta*X) (product : v*(P*Q)=N) :
    v*(P+Q)^2=v*delta^2*X^2+4*N := by
  calc
    _ = v*(Q-P)^2+4*(v*(P*Q)) := by ring
    _ = _ := by rw [gap,product]; ring

/-- A quadratic with two nonconstant affine coordinates and a positive product excess
cannot be a negative multiple of a perfect square. -/
theorem negative_slope_discriminant {s v x L : ℝ} (hs : s<0)
    (attained : L < x*(s*x+v)) : 0<v^2+4*s*L := by
  nlinarith [sq_nonneg (2*s*x+v), mul_neg_of_neg_of_pos hs (sub_pos.mpr attained)]

/-- Common dyadic step schedules preserve a suitably scaled difference. -/
theorem shared_step {P Q X d t A B : ℤ}
    (old : Q-P=d*X) (left : A+1=t*P) (right : B+1=t*Q) :
    B-A=d*(t*X) := by
  calc
    _ = t*(Q-P) := by nlinarith
    _ = _ := by rw [old]; ring

/-- For the square-denominator branch, factoring the two neighbors gives the entire search. -/
theorem square_neighbors {s y K X : ℤ} (square : (s*y)^2=K*X^2+1) :
    (s*y-1)*(s*y+1)=K*X^2 := by nlinarith

end Erdos1052.NormalizedForestRoots

#print axioms Erdos1052.NormalizedForestRoots.two_root_product
#print axioms Erdos1052.NormalizedForestRoots.discriminant
#print axioms Erdos1052.NormalizedForestRoots.negative_slope_discriminant
#print axioms Erdos1052.NormalizedForestRoots.shared_step
#print axioms Erdos1052.NormalizedForestRoots.square_neighbors
