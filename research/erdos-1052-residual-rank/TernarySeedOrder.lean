import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Erdos1052.TernarySeedOrder

/-- The 2-part of any divisor of 3^(2t)-1 divides 8t. -/
theorem two_part {w t : ℕ} (ht : t ≠ 0)
    (h : 2^w ∣ 3^(2*t)-1) : 2^w ∣ 8*t := by
  have hpos : 1 < 3^(2*t) := Nat.one_lt_pow (by omega) (by decide)
  have hv := (padicValNat_dvd_iff_le (by omega : 3^(2*t)-1 ≠ 0)).mp h
  have lte := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide)
    (n := 2*t) (by omega) (even_two_mul t)
  have v2 : padicValNat 2 2 = 1 := padicValNat.prime_pow 1
  have v4 : padicValNat 2 4 = 2 := padicValNat.prime_pow 2
  have v8 : padicValNat 2 8 = 3 := padicValNat.prime_pow 3
  change padicValNat 2 (3^(2*t)-1) + 1 =
    padicValNat 2 4 + padicValNat 2 2 + padicValNat 2 (2*t) at lte
  rw [padicValNat.mul (by decide) ht, v4, v2] at lte
  apply (padicValNat_dvd_iff_le (by positivity : 8*t ≠ 0)).mpr
  rw [padicValNat.mul (by decide) ht, v8]
  omega

/-- A ternary predecessor gives an odd exponent that kills 2^8 modulo p. -/
theorem odd_annihilator {p e t : ℕ} [Fact p.Prime] (hp : 3 < p)
    (he : e ≠ 0) (ht : t ≠ 0) (edge : p^e+1 = 2*3^t) :
    ∃ u : ℕ, Odd u ∧ (2 : ZMod p)^(8*u) = 1 := by
  obtain ⟨w,u,hu,split⟩ := Nat.exists_eq_two_pow_mul_odd (n := p-1) (by omega)
  have hpos : 0 < 3^t := by positivity
  obtain ⟨v,hv⟩ := (show Odd (3^t) from (by decide : Odd 3).pow)
  have blocks : p^e-1 ∣ 3^(2*t)-1 := by
    use v+1
    rw [Nat.mul_comm 2 t, pow_mul, hv]
    have hval : p^e-1 = 4*v := by omega
    rw [hval]
    have aux : (2*v+1)^2 = 4*v*(v+1)+1 := by ring
    omega
  have divides := (Nat.sub_one_dvd_pow_sub_one p e).trans blocks
  have pw : 2^w ∣ p-1 := ⟨u,split⟩
  obtain ⟨c,hc⟩ := two_part ht (pw.trans divides)
  have long : t*(8*u) = (p-1)*c := by rw [split]; nlinarith [congrArg (· * u) hc]
  have eqz : (p : ZMod p)^e+1 = 2*3^t := by
    simpa using congrArg (fun x : ℕ => (x : ZMod p)) edge
  simp [he] at eqz
  have hn : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    intro bad
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp bad
    exact (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) hd)
  have pow3 : (3 : ZMod p)^(t*(8*u)) = 1 := by
    rw [long, pow_mul, ZMod.pow_card_sub_one_eq_one hn, one_pow]
  refine ⟨u,hu,?_⟩
  have cancel := congrArg (fun x : ZMod p => x^(8*u)) eqz
  simpa [mul_pow, ←pow_mul, pow3] using cancel.symm

/-- No prime divisor of 2^(8a)+1 has a full power one below twice a 3-power. -/
theorem no_ternary_predecessor {p e t a : ℕ} [Fact p.Prime] (hp : 3 < p)
    (he : e ≠ 0) (ht : t ≠ 0) (seed : p ∣ 2^(8*a)+1) :
    p^e+1 ≠ 2*3^t := by
  intro edge
  obtain ⟨u,hu,kill⟩ := odd_annihilator hp he ht edge
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at hz
  have neg : (2 : ZMod p)^(8*a) = -1 := by linear_combination hz
  have same : (2 : ZMod p)^((8*a)*u) = 1 := by
    rw [show (8*a)*u = (8*u)*a by ring, pow_mul, kill, one_pow]
  rw [pow_mul, neg, hu.neg_one_pow] at same
  have z : (2 : ZMod p) = 0 := by linear_combination -same
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp z
  exact (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) hd)

end Erdos1052.TernarySeedOrder

#print axioms Erdos1052.TernarySeedOrder.two_part
#print axioms Erdos1052.TernarySeedOrder.odd_annihilator
#print axioms Erdos1052.TernarySeedOrder.no_ternary_predecessor
