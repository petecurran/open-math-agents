import Mathlib.Tactic

namespace Erdos1052.SeedCofactorWalk

/-- Eliminating the common denominator gives the two-index shift identity. -/
theorem quotient_step {X k u v : ℕ} (hi : (X+1)*u=X^(k+2)+1)
    (lo : (X+1)*v=X^k+1) : u+X=X^2*v+1 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<X+1 by omega)
  rw [pow_add] at hi
  nlinarith [congrArg (fun z : ℕ => X^2*z) lo]

/-- At the last ordinary predecessor the remaining shifted numerator
is twice the binary base times the next quotient. -/
theorem last_predecessor {b u v : ℕ} (hb : 0<b)
    (step : u+2*b=(2*b)^2*v+1) (hu : 1≤u) (hv : 0<v) :
    2+(u-1)/b=4*b*v := by
  have pos : 0 < b*v := Nat.mul_pos hb hv
  have bpos : 2 ≤ 4*b*v := by nlinarith
  have ht : u-1 = b*(4*b*v-2) := by
    have cancel := Nat.sub_add_cancel bpos
    nlinarith [congrArg (fun z : ℕ => b*z) cancel, Nat.sub_add_cancel hu]
  rw [ht, Nat.mul_div_cancel_left _ hb]
  omega

/-- Two unequal full checkpoints cannot both spend the same prime base. -/
theorem forced_absence {F : Set ℕ} {x y p : ℕ} (different : x≠y)
    (atMostOne : ∀ u ∈ F, ∀ v ∈ F, p∣u → p∣v → u=v)
    (left : p∣x) (right : p∣y) : x ∉ F ∨ y ∉ F := by
  by_cases hx : x ∈ F
  · exact Or.inr (fun hy => different (atMostOne x hx y hy left right))
  · exact Or.inl hx

end Erdos1052.SeedCofactorWalk

#print axioms Erdos1052.SeedCofactorWalk.quotient_step
#print axioms Erdos1052.SeedCofactorWalk.last_predecessor
#print axioms Erdos1052.SeedCofactorWalk.forced_absence
