import SeedPrimeLift

namespace Erdos1052.DyadicSupplierCut

/-- Every odd prime dividing the increment of a multiple-of-2^t power
lies in the 1 modulo 2^(t+1) residue class. -/
theorem high_divisor {p b e t : ℕ} (prime : p.Prime) (odd : 2 < p)
    (he : 0<e) (level : 2^t ∣ e) (shift : p ∣ b^e+1) :
    2^(t+1) ∣ p-1 := by
  let _ : Fact p.Prime := ⟨prime⟩
  have eqn := (ZMod.natCast_eq_zero_iff _ _).mpr shift
  push_cast at eqn
  have hm : (b : ZMod p)^e = -1 := by linear_combination eqn
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro h
    have z : (2 : ZMod p)=0 := by linear_combination -h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) odd) ((ZMod.natCast_eq_zero_iff 2 p).mp z)
  have nz : (b : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow he.ne'] at hm
    exact (neg_ne_zero.mpr one_ne_zero) hm.symm
  have full : (b : ZMod p)^(2*e)=1 := by
    rw [Nat.mul_comm,pow_mul,hm]
    ring
  have powDiv : 2^(t+1) ∣ 2*e := by
    rw [pow_succ,Nat.mul_comm (2^t)]
    exact Nat.mul_dvd_mul_left 2 level
  exact (SeedPrimeLift.whole_order_power (b : ZMod p) Nat.prime_two full
    (hm ▸ hn) powDiv).trans (ZMod.orderOf_dvd_card_sub_one nz)

/-- A nonempty set of odd exact components must have an outside supplier
whenever the product of their full demands divides the indicated ledger. -/
theorem outside_shares {ι : Type*} (s : Finset ι) (x oddPart : ι → ℕ)
    (active : s.Nonempty) (large : ∀ i ∈ s, 1 < x i)
    (pos : ∀ i ∈ s, 0 < oddPart i) (loss : ∀ i ∈ s, 2*oddPart i ≤ x i+1)
    (external : ℕ)
    (ledger : (∏ i ∈ s, x i) ∣ external * (∏ i ∈ s, oddPart i)) :
    ¬ (∏ i ∈ s, x i).Coprime external := by
  intro cop
  have strict : ∏ i ∈ s, oddPart i < ∏ i ∈ s, x i :=
    Finset.prod_lt_prod_of_nonempty pos (fun i hi => by
      have := loss i hi
      have := large i hi
      omega) active
  have rhs := Finset.prod_pos pos
  exact (Nat.not_le_of_lt strict) (Nat.le_of_dvd rhs (cop.dvd_of_dvd_mul_left ledger))

/-- Exact modular arithmetic for a unique odd-exponent donor. -/
theorem unique_donor_residue {r e : ℕ} (re : r%4=1) (odd : Odd e)
    (stripped : ((r^e+1)/2)%4=1) : r%8=1 := by
  obtain ⟨k,hk⟩ := odd
  have sq : r^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have h : r%8=1 ∨ r%8=5 := by omega
    rcases h with h|h <;> rw [h]
  have eq : r^e%8=r%8 := by
    rw [hk,show 2*k+1=k*2+1 by omega,pow_succ,Nat.mul_comm k 2,pow_mul,Nat.mul_mod,
      Nat.pow_mod (r^2),sq,one_pow]
    simp
  omega

end Erdos1052.DyadicSupplierCut

#print axioms Erdos1052.DyadicSupplierCut.high_divisor
#print axioms Erdos1052.DyadicSupplierCut.outside_shares
#print axioms Erdos1052.DyadicSupplierCut.unique_donor_residue
