import ScaledSeedCount

/-! Small finite arithmetic certificate for even common outside periods. -/
namespace Erdos1052.EvenPeriodCases
open Finset ScaledSeedCount

def binaryWeight (t : ℕ) := (if t%2=0 then 1 else 2)*((t+correction 8 t)/8)
def rows : List (ℕ × ℕ) := [(2,1),(3,1),(5,1),(5,2),(6,3),(7,3),(10,5),(11,5),(15,7)]

private theorem full_cap (t : ℕ) : correction 8 t ≤ 119 :=
  (correction_le 8 t).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem short_cap :
    ∀ i ∈ Icc 1 468, correction 8 i ≤ 25 := by decide +kernel

-- A table of binary weights is checked once, before searching all the pairs.
private def weights : Array ℕ := #[0,2,1,2,1,4,2,4,1,4,2,4,2,4,3,6,2,6,4,6,3,6,3,6,3,8,4,8,4,8,5,8,4,10,5,12,5,10,5,10,5,12,7,12,6,14,6,12,6,14,7,14,7,14,8,16,7,16,8,16,8,16,8,18,8,18,9,18,9,18,10,18,9,20,10,22,10,20,11,20,10,22,11,22,11,24,11,24,11,24,14,24,12]

set_option maxRecDepth 16000 in
private theorem checked_weights :
    ∀ i ∈ Icc 1 92, binaryWeight i=weights[i]! := by decide +kernel

set_option maxRecDepth 16000 in
private theorem candidates : ∀ i ∈ Icc 1 92, ∀ j ∈ Icc 1 (i/2),
    i+1 ≤ weights[i]!+weights[j]!+j → (i,j) ∈ rows := by decide +kernel

theorem nine {a u : ℕ} (apos : 0<a) (upos : 0<u) (small : 2*u≤a)
    (needed : a+1 ≤ binaryWeight a+binaryWeight u+u) : (a,u)∈rows := by
  have general (z : ℕ) : 8*binaryWeight z ≤ 2*(z+correction 8 z) := by
    have d := Nat.div_mul_le_self (z+correction 8 z) 8
    unfold binaryWeight
    split <;> omega
  have one := general a
  have two := general u
  have relation : a+8≤2*(correction 8 a+correction 8 u) := by omega
  have rough : a≤468 := by have := full_cap a; have := full_cap u; omega
  have aCap := short_cap a (mem_Icc.mpr ⟨apos,rough⟩)
  have uCap := short_cap u (mem_Icc.mpr ⟨upos,by omega⟩)
  have aIn : a∈Icc 1 92 := mem_Icc.mpr ⟨apos,by omega⟩
  have uIn : u∈Icc 1 92 := mem_Icc.mpr ⟨upos,by omega⟩
  rw [checked_weights a aIn,checked_weights u uIn] at needed
  exact candidates a aIn u (mem_Icc.mpr ⟨upos,by omega⟩) needed

#print axioms nine
end Erdos1052.EvenPeriodCases
