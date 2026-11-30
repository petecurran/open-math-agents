import Mathlib.Tactic

namespace Erdos1052.CommonCoreTransfer

/-- Cancellation of the common odd abundance in two complete solutions. -/
theorem compare_cores {x y l r h : ℚ} (hx : x*l*h=2) (hy : y*r*h=2) :
    x*l=y*r := by
  have hh : h ≠ 0 := by intro z; simp [z] at hx
  exact mul_right_cancel₀ hh (hx.trans hy.symm)

/-- A transfer which changes a single simple prime determines its value. -/
theorem one_new_prime {X K p : ℤ}
    (eqn : (X*K+1)*(p+1)=K*(X+1)*p) :
    (K-1)*p=X*K+1 := by
  linear_combination -eqn

/-- The same relation also gives sufficiency when the prime is available. -/
theorem transfer_back {X K p : ℤ} (h : (K-1)*p=X*K+1) :
    (X*K+1)*(p+1)=K*(X+1)*p := by
  linear_combination -h

/-- Two distinct seed roots of the required minimum size exceed the new seed
when the second exponent is at most twice the first. -/
theorem two_roots_too_large {X P Q : ℕ} (h : 0<X) (hp : X<P) (hq : X<Q) :
    X*X+1<P*Q := by
  have hprod : (X+1)*(X+1) ≤ P*Q := Nat.mul_le_mul hp hq
  nlinarith

end Erdos1052.CommonCoreTransfer

#print axioms Erdos1052.CommonCoreTransfer.compare_cores
#print axioms Erdos1052.CommonCoreTransfer.one_new_prime
#print axioms Erdos1052.CommonCoreTransfer.transfer_back
#print axioms Erdos1052.CommonCoreTransfer.two_roots_too_large
