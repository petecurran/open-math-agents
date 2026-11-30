import EvenPeriodWeight
import ScaledSeedCount
import OutsideOrderParity
import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

/-! For every fixed positive margin below twice the binary exponent, only
finitely many unitary perfect numbers can have an even outside period that small. -/
namespace Erdos1052.EvenPeriodFiniteness
open Finset EvenPeriodWeight

private theorem prime_card {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (pos : 0<n.factorization 2) : n.primeFactors.card ≤ n.factorization 2+2 := by
  let S := n.primeFactors.erase 2
  have odd (p : ℕ) (hp : p∈S) : Odd p := by
    obtain ⟨h,mem⟩ := mem_erase.mp hp
    exact (Nat.prime_of_mem_primeFactors mem).odd_of_ne_two h
  have one (p : ℕ) (hp : p∈S) : 1 ≤ (p^(n.factorization p)+1).factorization 2 := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp
    obtain ⟨i,hi⟩ := (odd p hp).pow (n:=n.factorization p)
    omega
  have count : S.card ≤ n.factorization 2+1 := calc
    _ = ∑ _p ∈ S,1 := by simp
    _ ≤ _ := (sum_le_sum one).trans (le_of_eq (OutsideOrderBudget.total_weight up pos))
  have sub : n.primeFactors ⊆ insert 2 S := by
    intro p hp
    by_cases h : p=2
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hp⟩))
  exact ((card_le_card sub).trans (card_insert_le 2 S)).trans (by omega)

private theorem bound {a u j : ℕ} (ap : 0<a) (up : 0<u) (jp : 0<j)
    (gap : j*u+a ≤ j*a)
    (sum : a+1 ≤ weightFactor a*(2^a+1:ℕ).primeFactors.card+
      weightFactor u*(2^u+1:ℕ).primeFactors.card+u) :
    a ≤ ∑ p∈ScaledSeedCount.small (8*j),ScaledSeedCount.cost (8*j) p := by
  let k := 8*j
  let C := ∑ p∈ScaledSeedCount.small k,ScaledSeedCount.cost k p
  let h (t : ℕ) := (2^t+1:ℕ).primeFactors.card
  have card (t : ℕ) (tp : 0<t) : k*h t ≤ t+C :=
    (ScaledSeedCount.count k t tp).trans (Nat.add_le_add_left (ScaledSeedCount.correction_le k t) t)
  have factor (t : ℕ) : weightFactor t ≤ 2 := by simp [weightFactor]; split <;> omega
  have budget : a+1 ≤ 2*h a+2*h u+u := by
    apply sum.trans
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (factor a))
      (Nat.mul_le_mul_right _ (factor u))) u
  have ua : u≤a := Nat.le_of_mul_le_mul_left (show j*u≤j*a by omega) jp
  have rescale := Nat.mul_le_mul_left k budget
  have pay : k*u+8*a ≤ k*a := by
    dsimp [k]
    nlinarith only [Nat.mul_le_mul_left 8 gap]
  have first := card a ap
  have second := card u up
  change a≤C
  nlinarith only [rescale,pay,first,second,ua]

/-- Use the positive integer j to specify the relative margin. If every
outside prime divides 2^(2u)-1 and u/a ≤ 1-1/j, the family is finite. -/
theorem finite_below_twice (j : ℕ) (jp : 0<j) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ u : ℕ, 0<u ∧
      j*u+n.factorization 2 ≤ j*n.factorization 2 ∧
      ∀ p∈n.primeFactors.erase 2, ¬p ∣ 2^n.factorization 2+1 → p∣2^(2*u)-1}.Finite := by
  let C := ∑ p∈ScaledSeedCount.small (8*j),ScaledSeedCount.cost (8*j) p
  apply (OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (C+2)).subset
  rintro n ⟨up,u,upos,gap,period⟩
  have apos : 0<n.factorization 2 := by
    by_contra! zero
    have eq : n.factorization 2=0 := by omega
    rw [eq,mul_zero,add_zero] at gap
    have positive := Nat.mul_pos jp upos
    omega
  have ab := bound apos upos jp gap (budget up apos upos rfl period)
  exact ⟨up,(prime_card up apos).trans (Nat.add_le_add_right ab 2)⟩

/-- If odd outside orders leave a fixed fractional shortfall and the sum
of even outside orders has a linear bound, the family is finite. -/
theorem finite_of_order_sums (j C : ℕ) (jp : 0<j) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      j*OutsideOrderParity.degree (OutsideOrderParity.oddBases n)+n.factorization 2 ≤ j*n.factorization 2 ∧
      OutsideOrderParity.degree (OutsideOrderParity.evenBases n) ≤ C*n.factorization 2}.Finite := by
  let k := 4*j*(C+1)
  let B := ∑ p∈ScaledSeedCount.small (8*j),ScaledSeedCount.cost (8*j) p
  have kp : 0<k := by dsimp [k]; positivity
  apply (OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (B+8*j*2^k+2)).subset
  rintro n ⟨up,odd,even⟩
  let a := n.factorization 2
  let s := (2^a+1:ℕ).primeFactors.card
  let o := OutsideOrderParity.degree (OutsideOrderParity.oddBases n)
  let e := OutsideOrderParity.degree (OutsideOrderParity.evenBases n)
  have pos : 0<a := OMA.R_Erdos1052_erdos_1052_R4_H1_R1.even_of_unitary_perfect up
  change j*o+a≤j*a at odd
  change e≤C*a at even
  have seed : 8*j*s ≤ a+B := (ScaledSeedCount.count (8*j) a pos).trans
    (Nat.add_le_add_left (ScaledSeedCount.correction_le (8*j) a) a)
  have crossing : k*(a+1) ≤ k*(2*s+o)+2*(k*2^k+e) := OutsideOrderParity.tradeoff up pos k
  have price : 8*j*C*a ≤ 2*k*a := by dsimp [k]; nlinarith only [Nat.zero_le (8*j*a)]
  have scaled : k*a ≤ k*(B+8*j*2^k) := by
    nlinarith only [Nat.mul_le_mul_left (4*j) crossing,Nat.mul_le_mul_left (4*k) odd,
      Nat.mul_le_mul_left k seed,Nat.mul_le_mul_left (8*j) even,price,Nat.zero_le (4*j*k)]
  exact ⟨up,(prime_card up pos).trans (Nat.add_le_add_right (Nat.le_of_mul_le_mul_left scaled kp) 2)⟩

#print axioms finite_of_order_sums
#print axioms finite_below_twice
end Erdos1052.EvenPeriodFiniteness
