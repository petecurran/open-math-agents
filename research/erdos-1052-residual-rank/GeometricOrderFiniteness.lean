import OrderCover
import GeometricOrderEstimates

/-! A bounded number of geometric order classes gives a finite family of unitary perfect numbers. -/
namespace Erdos1052.GeometricOrderFiniteness
open Finset

theorem finite_of_geometric_orders (F : ℕ → ℕ → ℕ) (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ B : Finset ℕ, B.card≤K ∧
      ∀ p ∈ n.primeFactors.erase 2, ∃ b ∈ B, Fits F b p}.Finite := by
  classical
  obtain ⟨d,U,dp,cap⟩ := OrderCover.bounded_of_low_mass_cover (fun _ => True)
    (fun _ b p => Fits F b p) (top F) (fun _ _ _ _ _ _ h => h)
    (fun _ b p _ => upper F b p) (fun η ep => by
      obtain ⟨D,pos,small⟩ := light F η ep
      refine ⟨D,pos,?_⟩
      intro n _ _ d b _ hb S _ h
      exact small b hb S h) K 2
  apply (Set.finite_Iic U).subset
  rintro n ⟨h,B,hb,cover⟩
  apply cap trivial h B hb
  intro p hp
  by_cases two : p=2
  · exact Or.inl (by omega)
  · exact Or.inr (cover p (mem_erase.mpr ⟨two,hp⟩))

#print axioms finite_of_geometric_orders
end Erdos1052.GeometricOrderFiniteness
