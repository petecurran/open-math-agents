import SieveDyadicOrbit

/-! Exact finite identification of the exceptional 17-letter orbit. -/
namespace Erdos1052.SieveExceptionalOrbit
open SieveWordExpansion SieveDyadicOrbit
abbrev D := 247357937827
abbrev seed := 172660056857

/-- The canonical 17-letter pattern from the registered row with prime 61. -/
def letter (i : ℕ) := Nat.testBit 122780 (i%17)
def prefix107 := SieveForcedWalk.read letter 0 107

private theorem residue (x label : ℕ → ℕ)
    (units : ∀ i, (x i).Coprime D) (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD D]) (i : ℕ)
    (word : SieveForcedWalk.read (fun j => decide (label j=2048)) i 107=prefix107)
    (p : ℕ) (big : 1<p) (dv : p∣D)
    (check : ∀ v : Fin p, allowed (next p (by omega)) (fun u => u.val != 0) v prefix107=true →
      v.val=seed%p) : x i ≡ seed [MOD p] := by
  let r (t : ℕ) : Fin p := ⟨x t%p,Nat.mod_lt _ (by omega)⟩
  obtain ⟨st,un⟩ := project x label D p big dv units alphabet edges
  have ok := (walk_read (next p (by omega)) (fun u => u.val != 0) r
    (fun t => decide (label t=2048)) st un i 107).2
  rw [word] at ok
  exact check _ ok

/-- Following the canonical word for 107 consecutive edges uniquely
determines the original residue before the first edge. -/
theorem unique_start (x label : ℕ → ℕ)
    (units : ∀ i, (x i).Coprime D) (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD D]) (i : ℕ)
    (word : SieveForcedWalk.read (fun j => decide (label j=2048)) i 107=prefix107) :
    x i % D=seed := by
  have h7 := residue x label units alphabet edges i word 7 (by decide) (by decide) (by decide)
  have h11 := residue x label units alphabet edges i word 11 (by decide) (by decide) (by decide)
  have h13 := residue x label units alphabet edges i word 13 (by decide) (by decide) (by decide)
  have h17 := residue x label units alphabet edges i word 17 (by decide) (by decide) (by decide)
  have h19 := residue x label units alphabet edges i word 19 (by decide) (by decide) (by decide)
  have h23 := residue x label units alphabet edges i word 23 (by decide) (by decide) (by decide)
  have h29 := residue x label units alphabet edges i word 29 (by decide) (by decide) (by decide)
  have h31 := residue x label units alphabet edges i word 31 (by decide) (by decide) (by decide)
  have h37 := residue x label units alphabet edges i word 37 (by decide) (by decide) (by decide)
  have c11 : x i ≡ seed [MOD 7*11] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨h7,h11⟩
  have c13 : x i ≡ seed [MOD 77*13] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨c11,h13⟩
  have c17 : x i ≡ seed [MOD 1001*17] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨c13,h17⟩
  have c19 : x i ≡ seed [MOD 17017*19] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨c17,h19⟩
  have c23 : x i ≡ seed [MOD 323323*23] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨c19,h23⟩
  have c29 : x i ≡ seed [MOD 7436429*29] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨c23,h29⟩
  have c31 : x i ≡ seed [MOD 215656441*31] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨c29,h31⟩
  have c37 : x i ≡ seed [MOD 6685349671*37] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨c31,h37⟩
  exact c37

/-- Two distinct unit starts survive the first 106 edges. This witnesses
sharpness for a finite local test using only the nine-prime modulus. -/
theorem prefix106_witnesses :
    let a : Fin D := 172660056857
    let b : Fin D := 152604007844
    let w := SieveForcedWalk.read letter 0 106
    a ≠ b ∧ allowed (next D (by decide)) (fun v => decide (v.val.Coprime D)) a w=true ∧
      allowed (next D (by decide)) (fun v => decide (v.val.Coprime D)) b w=true := by decide

#print axioms unique_start
#print axioms prefix106_witnesses
end Erdos1052.SieveExceptionalOrbit
