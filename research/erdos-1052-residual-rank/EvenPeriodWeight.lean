import OutsideOrderBudget

/-! An even common period for the outside primes puts most of their
binary valuation in the primes that divide the Mersenne number at its half. -/
namespace Erdos1052.EvenPeriodWeight
open Finset

theorem split_square (r : ℕ) :
    (2^(2*r)-1:ℕ)=(2^r-1)*(2^r+1) := by
  have pos : 1 ≤ (2:ℕ)^r := Nat.one_le_two_pow
  have pred := Nat.sub_add_cancel pos
  rw [show 2*r=r+r by omega,pow_add]
  nlinarith only [congrArg (fun t : ℕ => t*2^r) pred,pred,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity : (2:ℕ)^r ≠ 0) (by positivity : (2:ℕ)^r ≠ 0)))]

theorem square_seed_weight {p u e : ℕ} (pp : p.Prime) (odd : p≠2)
    (div : p∣2^(2*u)+1) : (p^e+1).factorization 2 ≤ 1 := by
  apply (OrderBinaryBudget.shifted_weight_le (pp.odd_of_ne_two odd)).trans
  by_contra! high
  have four := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
    (show 2≤(p+1).factorization 2 by omega)
  have : Fact p.Prime := ⟨pp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at eq
  have square : ((2:ZMod p)^u)^2 = -1 := by
    rw [show 2*u=u*2 by omega,pow_mul] at eq
    linear_combination eq
  have forbid := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  norm_num at four
  exact forbid (by omega)

def weightFactor (a : ℕ) := if a%2=0 then 1 else 2

theorem seed_group (z : ℕ) (G : Finset ℕ) (e : ℕ → ℕ)
    (props : ∀ p∈G, p.Prime ∧ p≠2 ∧ p ∣ 2^z+1) :
    (∑ p∈G,(p^(e p)+1).factorization 2) ≤ weightFactor z*(2^z+1:ℕ).primeFactors.card := by
  have sub : G ⊆ (2^z+1:ℕ).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(props p hp).1,(props p hp).2.2,Nat.succ_ne_zero _⟩
  calc
    _ ≤ ∑ _p∈G,weightFactor z := sum_le_sum (fun p hp => by
      obtain ⟨pp,odd,dv⟩ := props p hp
      by_cases even : z%2=0
      · rw [show z=2*(z/2) by omega] at dv
        simpa [weightFactor,even] using square_seed_weight (e:=e p) pp odd dv
      · simpa [weightFactor,even] using OutsideOrderBudget.seed_weight (e:=e p) pp odd dv)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (weightFactor z) (card_le_card sub)

theorem budget {n a u : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (apos : 0<a) (upos : 0<u)
    (exp : n.factorization 2=a)
    (period : ∀ p∈n.primeFactors.erase 2, ¬p ∣ 2^a+1 → p∣2^(2*u)-1) :
    a+1 ≤ weightFactor a*(2^a+1:ℕ).primeFactors.card +
      weightFactor u*(2^u+1:ℕ).primeFactors.card + u := by
  classical
  let S := n.primeFactors.erase 2
  let w := fun p => (p^n.factorization p+1).factorization 2
  let low := fun p : ℕ => p∣2^u-1
  let middle := fun p : ℕ => p∣2^u+1
  let L := S.filter low
  let M := (S.filter (fun p => ¬low p)).filter middle
  let H := (S.filter (fun p => ¬low p)).filter (fun p => ¬middle p)
  have data (p : ℕ) (hp : p∈S) : p.Prime ∧ p≠2 := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors mem,odd⟩
  have last (p : ℕ) (hp : p∈H) : p∣2^a+1 := by
    obtain ⟨left,noM⟩ := mem_filter.mp hp
    obtain ⟨mem,noL⟩ := mem_filter.mp left
    by_contra noSeed
    have dv := period p mem noSeed
    rw [split_square] at dv
    exact ((data p mem).1.dvd_mul.mp dv).elim noL noM
  have weight := OutsideOrderBudget.total_weight up (by omega)
  have first := sum_filter_add_sum_filter_not S low w
  have second := sum_filter_add_sum_filter_not (S.filter (fun p => ¬low p)) middle w
  have lsum : ∑ p∈L,w p ≤ u := by
    have budget := OrderBinaryBudget.divisor_budget (2^u-1) (by have := Nat.one_lt_two_pow upos.ne'; omega)
      L (fun p => n.factorization p) (by
        intro p hp
        obtain ⟨mem,dv⟩ := mem_filter.mp hp
        exact ⟨(data p mem).1,(data p mem).2,dv⟩)
    have lim : 2^(∑ p∈L,w p)<2^(u+1) := by rw [pow_succ]; dsimp [w]; omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lim)
  have msum := seed_group u M (fun p => n.factorization p) (by
    intro p hp
    obtain ⟨left,dv⟩ := mem_filter.mp hp
    have pair := data p (mem_filter.mp left).1
    exact ⟨pair.1,pair.2,dv⟩)
  have hsum := seed_group a H (fun p => n.factorization p) (by
    intro p hp
    have pair := data p (mem_filter.mp (mem_filter.mp hp).1).1
    exact ⟨pair.1,pair.2,last p hp⟩)
  change (∑ p∈M,w p)≤_ at msum
  change (∑ p∈H,w p)≤_ at hsum
  change (∑ p∈S,w p)=n.factorization 2+1 at weight
  change (∑ p∈L,w p)+(∑ p∈S.filter (fun p => ¬low p),w p)=∑ p∈S,w p at first
  change (∑ p∈M,w p)+(∑ p∈H,w p)=_ at second
  omega

#print axioms budget
end Erdos1052.EvenPeriodWeight
