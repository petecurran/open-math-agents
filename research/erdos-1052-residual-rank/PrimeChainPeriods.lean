import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Explicit obstructions to each recurrent multiplier word from the
128/2048 sieve, read in the increasing direction. -/
namespace Erdos1052.PrimeChainPeriods

def advance (p m x : ℕ) := (m*x+(p-1))%p

def safe (p : ℕ) : List ℕ → ℕ → Bool
  | [], x => x != 0
  | m::w, x => x != 0 && safe p w (advance p m x)

def admits (p : ℕ) (w : List ℕ) := (List.range p).any (safe p w)

def word (s : String) (k : ℕ) : List ℕ :=
  (List.replicate k (s.toList.map (fun c => if c == '0' then 128 else 2048))).flatten

def Walk (p : ℕ) : List ℕ → ℕ → Prop
  | [], x => x%p ≠ 0
  | m::w, x => x%p ≠ 0 ∧ ∃ y, y+1=m*x ∧ Walk p w y

theorem safe_of_walk {p : ℕ} (hp : 0 < p) (w : List ℕ) (x : ℕ)
    (walk : Walk p w x) : safe p w (x%p) = true := by
  induction w generalizing x with
  | nil => simpa [Walk,safe] using walk
  | cons m w ih =>
    obtain ⟨nz,y,hy,tail⟩ := walk
    have step : advance p m (x%p)= y%p := by
      unfold advance
      rw [Nat.add_mod, Nat.mul_mod_mod, ← hy, ← Nat.add_mod]
      rw [show y+1+(p-1)=y+p by omega, Nat.add_mod_right]
    simp [safe,nz,step,ih y tail]

theorem impossible {p : ℕ} (hp : 0 < p) {w : List ℕ} (h : admits p w = false) :
    ∀ x, ¬ Walk p w x := by
  intro x walk
  have one := safe_of_walk hp w x walk
  have yes : admits p w = true := List.any_eq_true.mpr
    ⟨x%p,List.mem_range.mpr (Nat.mod_lt _ hp),one⟩
  simp [h] at yes

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem period_1 : ∀ x, ¬ Walk 127 (word "0" 126) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_2 : ∀ x, ¬ Walk 23 (word "1" 22) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_3 : ∀ x, ¬ Walk 31 (word "00110101111" 8) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_4 : ∀ x, ¬ Walk 61 (word "00111001111110111" 8) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_5 : ∀ x, ¬ Walk 37 (word "0000001001101011100010011010111" 5) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_6 : ∀ x, ¬ Walk 37 (word "000000110001010011000011101010000011001010011011101" 3) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_7 : ∀ x, ¬ Walk 37 (word "00000110000011111101010001000100110101110011100011010100000110101" 3) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_8 : ∀ x, ¬ Walk 37 (word "0000001000110001110101000110001000110000011000111001110111011111111100111" 2) x := by
  apply impossible (by decide)
  decide +kernel

theorem period_9 : ∀ x, ¬ Walk 37 (word "000000000100111011110011101001110110011101110011111000011111100111011101110001110100011111010000111000100111110111101" 2) x := by
  apply impossible (by decide)
  decide +kernel

#print axioms period_9
end Erdos1052.PrimeChainPeriods
