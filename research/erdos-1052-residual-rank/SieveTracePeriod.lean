import SievePackedTable

/-! Recover the actual letters in the original recurrence when a final
compressed vertex has a unique outgoing edge and that edge is a loop. -/
namespace Erdos1052.SieveTracePeriod
open SieveTraceGraph SieveForcedWalk

theorem read_get (raw : ℕ → Bool) (t n j : ℕ) (bound : j < n) :
    (SieveForcedWalk.read raw t n).getD j false = raw (t+j) := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [SieveForcedWalk.read, List.getD]
    | succ j =>
      simpa only [SieveForcedWalk.read, List.getD, List.getElem?_cons_succ, show t + 1 + j = t + (j+1) by omega] using
        ih (t+1) j (by omega)

theorem loop_letters {V : Type*} {g : Graph V} {raw : ℕ → Bool} (t : Trace g raw)
    (loops : ∀ v h, g.legal v h = true → g.go v h = v)
    (unique : ∀ v h k, g.legal v h = true → g.legal v k = true → h = k) :
    let w := g.word (t.state 0) (raw (t.time 0))
    0 < w.length ∧ ∀ j, raw (t.time 0+j) = w.getD (j % w.length) false := by
  let w := g.word (t.state 0) (raw (t.time 0))
  have same (i : ℕ) : t.state i = t.state 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (t.step i).trans ((loops _ _ (t.live i)).trans ih)
  have bit (i : ℕ) : raw (t.time i) = raw (t.time 0) :=
    unique _ _ _ (same i ▸ t.live i) (t.live 0)
  have words (i : ℕ) : g.word (t.state i) (raw (t.time i)) = w := by
    rw [same i,bit i]
  have advance (i : ℕ) : t.time (i+1) = t.time i+w.length := by
    rw [t.elapsed i,words i]
  have positive : 0 < w.length := by
    have h := t.increasing (show 0 < 1 by decide)
    rw [advance 0] at h
    omega
  have times (i : ℕ) : t.time i = t.time 0 + i*w.length := by
    induction i with
    | zero => simp
    | succ i ih => rw [advance i,ih,Nat.succ_mul,Nat.add_assoc]
  refine ⟨positive,fun j => ?_⟩
  let i := j / w.length
  let r := j % w.length
  have bound : r < w.length := Nat.mod_lt _ positive
  have localLetters := t.letters i
  rw [words i] at localLetters
  have one := read_get raw (t.time i) w.length r bound
  rw [localLetters] at one
  have decomp : i*w.length+r = j := by
    simpa only [i,r,Nat.mul_comm] using Nat.div_add_mod j w.length
  rw [times i,Nat.add_assoc,decomp] at one
  exact one.symm

/-- A finite comparison of the repeated edge word with a rotated target
suffices to locate that target in the original, uncompressed orbit. -/
theorem find_block {V : Type*} {g : Graph V} {raw : ℕ → Bool} (t : Trace g raw)
    (loops : ∀ v h, g.legal v h = true → g.go v h = v)
    (unique : ∀ v h k, g.legal v h = true → g.legal v k = true → h = k)
    (offset length : ℕ) (target : ℕ → Bool)
    (cert : let w := g.word (t.state 0) (raw (t.time 0))
            ∀ j : Fin length, w.getD ((offset+j.val) % w.length) false = target j.val) :
    ∃ i, ∀ j < length, raw (i+j) = target j := by
  obtain ⟨_, letters⟩ := loop_letters t loops unique
  refine ⟨t.time 0 + offset,fun j hj => ?_⟩
  rw [Nat.add_assoc,letters]
  exact cert ⟨j,hj⟩

theorem unpack_length (n code : ℕ) : (SievePackedTable.unpack n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp [SievePackedTable.unpack,ih]

theorem unpack_get (n code j : ℕ) (bound : j < n) :
    (SievePackedTable.unpack n code).getD j false = code.testBit j := by
  induction n generalizing code j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [SievePackedTable.unpack,List.getD]
    | succ j =>
      simpa only [SievePackedTable.unpack,List.getD,List.getElem?_cons_succ,Nat.testBit_div_two] using
        ih (code/2) j (by omega)

theorem decoded_bit (code j : ℕ) (pos : 0 < code.log2) :
    (SievePackedTable.decode code).getD (j % (SievePackedTable.decode code).length) false =
      code.testBit (j % code.log2) := by
  unfold SievePackedTable.decode
  rw [unpack_length,unpack_get _ _ _ (Nat.mod_lt _ pos)]

#print axioms decoded_bit
#print axioms loop_letters
#print axioms find_block
end Erdos1052.SieveTracePeriod
