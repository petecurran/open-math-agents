import SieveTerminalRings
import PrimeChainEventReduction

/-! Connect a trace in the final graph directly to the registered switching
hypothesis, including the exact pattern lengths and multiplier orientation. -/
namespace Erdos1052.SieveRegisteredCover
open SieveTraceGraph
namespace Event
abbrev H1 := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H1
end Event

theorem from_trace (transfer : ∀ (x label : ℕ → ℕ),
    (∀ i, (x i).Coprime 247357937827) →
    (∀ i, label i=128 ∨ label i=2048) →
    (∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) →
    Nonempty (Trace SieveTerminalRings.graph (fun i => decide (label i=2048)))) :
    Event.H1 := by
  intro x label units alphabet edges
  obtain ⟨t⟩ := transfer x label units alphabet edges
  have recover (i : ℕ) : label i = if decide (label i=2048) then 2048 else 128 := by
    rcases alphabet i with h|h <;> simp [h]
  rcases SieveTerminalRings.obstruction _ t with ⟨i,occ⟩|⟨i,occ⟩
  · refine ⟨(127,1,126,0),by decide,i,?_⟩
    intro j hj
    have h : decide (label (i+j)=2048) = false := occ j hj
    rw [recover,h]
    simp
  · refine ⟨(61,17,8,122780),by decide,i,?_⟩
    intro j hj
    have h : decide (label (i+j)=2048) = (122780 : ℕ).testBit (j%17) := occ j hj
    rw [recover,h]

#print axioms from_trace
end Erdos1052.SieveRegisteredCover
