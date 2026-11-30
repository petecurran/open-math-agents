import GeometricOrderFiniteness

/-! The binary exponent may be a power of two times an arbitrarily long
power of a moving odd prime. Only the multiplicative orders outside the
binary seed are counted. -/
namespace Erdos1052.PrimePowerOutsideFiniteness
open Finset GeometricOrderFiniteness OrderPacketDecay

noncomputable def outside (n a : ℕ) := ((n.primeFactors.erase 2).filter
  (fun p => ¬p ∣ 2^a+1)).image (fun p => orderOf (2 : ZMod p))

private theorem order_gt_one (p : ℕ) (pp : p.Prime) (odd : p ≠ 2) :
    1 < orderOf (2 : ZMod p) := by
  let _ : Fact (Nat.Prime p) := ⟨pp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro eq
    exact odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)))
  have pos := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one nz) (by have := pp.two_le; omega)
  by_contra! bad
  have eq : orderOf (2 : ZMod p)=1 := by omega
  have power := pow_orderOf_eq_one (2 : ZMod p)
  rw [eq,pow_one] at power
  have zero : (1 : ZMod p)=0 := by linear_combination power
  exact one_ne_zero zero

theorem finite (F : ℕ → ℕ → ℕ) (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ k l t : ℕ,
      l.Prime ∧ t ≤ F (2^(k+1)) l ∧ n.factorization 2=2^k*l^t ∧
      (outside n (n.factorization 2)).card ≤ K}.Finite := by
  classical
  let T (A l : ℕ) := max 1 (F A l)
  apply (finite_of_geometric_orders T (K+2)).subset
  rintro n ⟨up,k,l,t,lp,tcap,expo,ext⟩
  let A := 2^(k+1)
  let L := (outside n (n.factorization 2)).image (Nat.pair 1)
  let B := insert (Nat.pair A l) (insert (Nat.pair 1 A) L)
  refine ⟨up,B,?_,?_⟩
  · have rem : L.card ≤ K := card_image_le.trans ext
    dsimp only [B]
    grw [card_insert_le,card_insert_le]
    omega
  intro p member
  obtain ⟨odd,primeMem⟩ := mem_erase.mp member
  have pp := Nat.prime_of_mem_primeFactors primeMem
  have singleton (m : ℕ) (gt : 1 < m) (eq : orderOf (2 : ZMod p)=m) :
      Fits T (Nat.pair 1 m) p := by
    simp only [Fits,Nat.unpair_pair]
    exact ⟨pp,by decide,gt,0,by dsimp [T]; omega,by simpa using eq⟩
  by_cases seed : p ∣ 2^(n.factorization 2)+1
  · rw [expo] at seed
    obtain ⟨j,bound,shape⟩ := seed_order k l t p lp pp odd seed
    cases j with
    | zero =>
      refine ⟨Nat.pair 1 A, mem_insert_of_mem (mem_insert_self ..), singleton A ?_ ?_⟩
      · exact Nat.one_lt_two_pow (by omega)
      · simpa [A] using shape
    | succ j =>
      refine ⟨Nat.pair A l,mem_insert_self ..,?_⟩
      simp only [Fits,Nat.unpair_pair]
      exact ⟨pp,by dsimp [A]; positivity,lp.one_lt,j,by dsimp [T,A]; omega,shape⟩
  · let m := orderOf (2 : ZMod p)
    have inside : m ∈ outside n (n.factorization 2) := mem_image_of_mem _ (mem_filter.mpr ⟨member,seed⟩)
    have code : Nat.pair 1 m ∈ L := mem_image_of_mem _ inside
    exact ⟨Nat.pair 1 m,mem_insert_of_mem (mem_insert_of_mem code),singleton m (order_gt_one p pp odd) rfl⟩

/-- The exponent of the moving prime can equal the prime itself. -/
theorem finite_self_power (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ k l : ℕ,
      l.Prime ∧ n.factorization 2 = 2^k*l^l ∧
      (outside n (n.factorization 2)).card ≤ K}.Finite := by
  apply (finite (fun _ l => l) K).subset
  rintro n ⟨up,k,l,lp,expo,ext⟩
  exact ⟨up,k,l,l,lp,le_rfl,expo,ext⟩

#print axioms finite
#print axioms finite_self_power
end Erdos1052.PrimePowerOutsideFiniteness
