import VerifiedUnitaryExamples
import EvenPeriodCases
import EvenPeriodWeight
import MaximumAbundancy

/-! The least positive even common period outside the binary seed is at
least the binary exponent. Only 60 and 87360 can attain equality. -/
namespace Erdos1052.EvenPeriodClassification
open Finset EvenPeriodCases MaximumAbundancy

def pool (a u : ℕ) : Finset ℕ :=
  insert 2 ((2^a+1:ℕ).primeFactors ∪ (2^(2*u)-1:ℕ).primeFactors)

def maximum (a u : ℕ) : ℚ := ∏ p∈pool a u,(1+1/(leastPower a p:ℚ))
def candidate (a u : ℕ) := ∏ p∈pool a u,leastPower a p

private theorem check_rows : ∀ t ∈ rows.toFinset,
    maximum t.1 t.2 ≤ 2 ∧ (maximum t.1 t.2 = 2 →
    (candidate t.1 t.2=60 ∧ t.2=1) ∨ (candidate t.1 t.2=87360 ∧ t.2=3)) := by decide +kernel

private theorem order_test (m p : ℕ) :
    orderOf (2 : ZMod p) ∣ m ↔ p ∣ 2^m-1 := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1≤2^m)]
  exact sub_eq_zero.symm

theorem divisors_iff (n u : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ 0<u ∧ 2*u≤n.factorization 2 ∧
      ∀ p∈n.primeFactors.erase 2, ¬p∣2^n.factorization 2+1 → p∣2^(2*u)-1) ↔
      (n=60 ∧ u=1) ∨ (n=87360 ∧ u=3) := by
  classical
  constructor
  · rintro ⟨up,upos,small,period⟩
    let a := n.factorization 2
    have apos : 0<a := by dsimp [a]; omega
    have weight := EvenPeriodWeight.budget up apos upos rfl period
    have cost (z : ℕ) (zp : 0<z) :
        EvenPeriodWeight.weightFactor z*(2^z+1:ℕ).primeFactors.card ≤ binaryWeight z := by
      have counts := ScaledSeedCount.count 8 z zp
      have div : (2^z+1:ℕ).primeFactors.card ≤ (z+ScaledSeedCount.correction 8 z)/8 := by omega
      exact Nat.mul_le_mul_left _ div
    have nine := EvenPeriodCases.nine apos upos small
      (weight.trans (Nat.add_le_add_right (Nat.add_le_add (cost a apos) (cost u upos)) u))
    have row := check_rows (a,u) (List.mem_toFinset.mpr nine)
    obtain ⟨value,attained⟩ := saturated up (pool a u) (leastPower a) (by
      intro p hp
      rcases mem_insert.mp hp with rfl|mem
      · simp [leastPower]
      · have pp : p.Prime := (mem_union.mp mem).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
        by_cases two : p=2 <;> simp [leastPower,two,pp.pos])
      (by
        intro p hp
        by_cases two : p=2
        · exact mem_insert.mpr (Or.inl two)
        · apply mem_insert_of_mem
          have pp := Nat.prime_of_mem_primeFactors hp
          by_cases seed : p∣2^a+1
          · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pp,seed,Nat.succ_ne_zero _⟩)
          · have dv := period p (mem_erase.mpr ⟨two,hp⟩) seed
            have gt := Nat.one_lt_two_pow (show 2*u≠0 by omega)
            exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pp,dv,by omega⟩))
      (by
        intro p hp
        by_cases two : p=2
        · simp [leastPower,two,a]
        · have ep : n.factorization p ≠ 0 := by
            apply Finsupp.mem_support_iff.mp
            rwa [Nat.support_factorization]
          have dv : p ∣ p^(n.factorization p) := dvd_pow_self _ ep
          simpa [leastPower,two] using Nat.le_of_dvd (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) dv)
      row.1
    change n=candidate a u at value
    rw [value]
    exact row.2 attained
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨Erdos1052.isUnitaryPerfect_60,by decide,by decide +kernel,by decide +kernel⟩
    · exact ⟨Erdos1052.VerifiedUnitaryExamples.perfect87360,by decide,by decide +kernel,by decide +kernel⟩

theorem classify (n u : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ 0<u ∧ 2*u≤n.factorization 2 ∧
      ∀ p∈n.primeFactors.erase 2, ¬p∣2^n.factorization 2+1 → orderOf (2:ZMod p) ∣ 2*u) ↔
      (n=60 ∧ u=1) ∨ (n=87360 ∧ u=3) := by
  simpa only [order_test] using divisors_iff n u

theorem never_shorter {n u : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (upos : 0<u)
    (period : ∀ p∈n.primeFactors.erase 2, ¬p∣2^n.factorization 2+1 → orderOf (2:ZMod p) ∣ 2*u) :
    n.factorization 2 ≤ 2*u := by
  by_cases short : 2*u≤n.factorization 2
  · rcases (classify n u).mp ⟨up,upos,short,period⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  · omega

/-- Every positive common period, of either parity, exceeds half the binary exponent. -/
theorem any_period_gt_half {n m : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (mp : 0 < m)
    (period : ∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ n.factorization 2 + 1 →
      orderOf (2 : ZMod p) ∣ m) :
    n.factorization 2 < 2 * m := by
  by_contra! small
  have doubled (p : ℕ) (mem : p∈n.primeFactors.erase 2) (away : ¬p∣2^n.factorization 2+1) :
      orderOf (2 : ZMod p) ∣ 2 * m := (period p mem away).trans (dvd_mul_left m 2)
  rcases (classify n m).mp ⟨up,mp,small,doubled⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have impossible := (order_test 1 3).mp (period 3 (by decide +kernel) (by decide +kernel))
    exact (by decide : ¬3∣2^1-1) impossible
  · have impossible := (order_test 3 3).mp (period 3 (by decide +kernel) (by decide +kernel))
    exact (by decide : ¬3∣2^3-1) impossible

#print axioms any_period_gt_half
#print axioms classify
#print axioms never_shorter
end Erdos1052.EvenPeriodClassification
