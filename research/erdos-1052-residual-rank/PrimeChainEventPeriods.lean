import PrimeChainEventReduction

/-! Direct finite check for the nine modular word obstructions in the
128/2048 departure-count reduction. A nonzero walk is advanced from the
smaller end of the chain, using both the initial and final residues. -/

namespace Erdos1052.PrimeChainWordCheck

def multiplier (period bits i : ℕ) : ℕ :=
  if bits.testBit (i%period) then 2048 else 128

def survives (p period bits : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x != 0
  | k+1, i, x => x != 0 && survives p period bits k (i+1)
      ((multiplier period bits i*x+(p-1))%p)

theorem of_walk {p period bits L : ℕ} (hp : 0 < p) (x : ℕ → ℕ)
    (nz : ∀ j ≤ L, x j % p ≠ 0)
    (edges : ∀ j < L, x (j+1)+1 ≡ multiplier period bits j * x j [MOD p])
    (k i : ℕ) (bound : i+k ≤ L) : survives p period bits k i (x i % p)=true := by
  induction k generalizing i with
  | zero => simp [survives,nz i (by omega)]
  | succ k ih =>
    have e := (edges i (by omega)).symm.add_right (p-1)
    rw [show x (i+1)+1+(p-1)=x (i+1)+p by omega] at e
    change (multiplier period bits i*x i+(p-1))%p=(x (i+1)+p)%p at e
    rw [Nat.add_mod_right] at e
    have step : (multiplier period bits i*(x i%p)+(p-1))%p=x (i+1)%p := by
      rw [Nat.add_mod,Nat.mul_mod_mod,←Nat.add_mod,e]
    simp [survives,nz i (by omega),step,ih (i+1) (by omega)]

end Erdos1052.PrimeChainWordCheck

open Erdos1052.PrimeChainWordCheck

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2 := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(127,1,126,0),
     (23,1,22,1),
     (31,11,8,1964),
     (61,17,8,122780),
     (37,31,5,1972491840),
     (37,51,3,1646295689406656),
     (37,65,3,24799947569261965408),
     (37,73,2,8558981252857752947776),
     (37,117,2,123282114449161147100559742522585600)]
  have certificate : rows.all (fun b => decide (0 < b.1) &&
      !((List.range b.1).any (survives b.1 b.2.1 b.2.2.2 (b.2.1*b.2.2.1) 0))) = true := by
    decide +kernel
  intro b mem x nz edge
  have test := List.all_eq_true.mp certificate b mem
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
  have walk := of_walk (bits:=b.2.2.2) (period:=b.2.1) test.1 x nz edge
    (b.2.1*b.2.2.1) 0 (by omega)
  have yes : (List.range b.1).any (survives b.1 b.2.1 b.2.2.2 (b.2.1*b.2.2.1) 0) = true :=
    List.any_eq_true.mpr ⟨x 0 % b.1,List.mem_range.mpr (Nat.mod_lt _ test.1),walk⟩
  simp [test.2] at yes
