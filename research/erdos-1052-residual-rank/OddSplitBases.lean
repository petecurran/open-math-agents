import OddMultiSplit

/-! For any number of replacement components an odd source is a power of three
or has base seven modulo eight, and its original exponent is odd. -/
namespace Erdos1052.PrimePowerSplit
open FriendlyBlocks
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)

private theorem square_mod_eight {p : ℕ} (op : Odd p) : p^2 ≡ 1 [MOD 8] := by
  have om := Nat.odd_iff.mp op
  change p^2%8=1%8
  rw [Nat.pow_mod]
  have classes : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rcases classes with h|h|h|h <;> rw [h]

theorem odd_source {p t u : ℕ} (hp : p.Prime) (p2 : p≠2) (ht : 0 < t) (ou : Odd u)
    (card : 2≤u.primeFactors.card) (eq : (1+p^t)*u=U u*p^t) :
    Odd t ∧ (p=3 ∨ p%8=7) := by
  have hpp := hp.pos
  have sq := square_mod_eight (hp.odd_of_ne_two p2)
  have budget := (odd_component_budget ou eq).2
  have four := (pow_dvd_pow 2 card).trans budget
  have od : Odd t := by
    rcases Nat.even_or_odd t with ⟨d,h⟩|o
    · have e : p^t%8=1 := by rw [h,←two_mul,pow_mul]; simpa [Nat.ModEq] using sq.pow d
      change 4∣1+p^t at four
      omega
    · exact o
  refine ⟨od,?_⟩
  by_cases big : 3≤u.primeFactors.card
  · right
    have eight := (pow_dvd_pow 2 big).trans budget
    change 8 ∣ 1+p^t at eight
    obtain ⟨d,h⟩ := od
    have e : p^t%8=p%8 := by
      rw [h,pow_succ,pow_mul]; simpa [Nat.ModEq] using (sq.pow d).mul_right p
    omega
  left
  have two : u.primeFactors.card=2 := by omega
  obtain ⟨s,q,ne,support⟩ := Finset.card_eq_two.mp two
  have mem1 : s∈u.primeFactors := by simp [support]
  have mem2 : q∈u.primeFactors := by simp [support]
  have pr1 := Nat.prime_of_mem_primeFactors mem1
  have pr2 := Nat.prime_of_mem_primeFactors mem2
  have up : u≠0 := by rintro rfl; simp at ou
  let i:=u.factorization s
  let j:=u.factorization q
  have form : s^i*q^j=u := by
    simpa [support,ne,i,j] using prod_primeFactors_pow_self up
  have gain : U u=(1+s^i)*(1+q^j) := by simp [U,support,ne,i,j]
  have same : EqualGain (p^t) (s^i) (q^j) := by
    unfold EqualGain
    calc (p^t+1)*s^i*q^j = (1+p^t)*u := by rw [←form]; ring
         _ = _ := eq
         _ = _ := by rw [gain]; ring
  rcases shape hp pr1 pr2 ht same with ⟨k,hk,_,_,seed⟩|⟨k,hk,_,_,seed⟩
  · exact ((base_jump hp.two_le hk ⟨q^j,seed⟩).resolve_left (fun h => p2 h.1)).1
  · exact ((base_jump hp.two_le hk ⟨s^i,seed⟩).resolve_left (fun h => p2 h.1)).1

#print axioms odd_source
end Erdos1052.PrimePowerSplit
