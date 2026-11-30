"""Build the certificate that converts the final graph trace into a registered obstruction."""

from argparse import ArgumentParser
import json
from pathlib import Path

from generate_prime_chain_stages import enc, packed, proof_blocks


def render(raw):
    rows = [[None if edge is None else (edge[0], bytes.fromhex(edge[1])) for edge in row] for row in raw]
    count = len(rows)
    codes = [1 if e is None else enc(e[1]) for row in rows for e in row]
    dictionary = sorted(set(codes))
    indices = [dictionary.index(code) for code in codes]
    targets = [0 if e is None else e[0]+1 for row in rows for e in row]
    patterns = {e[1] for row in rows for e in row if e and any(e[1])}
    if len(patterns) != 1:
        raise ValueError('Unexpected number of nonconstant terminal words')
    exceptional, = patterns
    canonical = bytes((122780 >> (j % 17)) & 1 for j in range(17))
    offset = (exceptional*2).index(canonical)
    exceptional_id = dictionary.index(enc(exceptional))
    data = '\n'.join([packed('newDest', targets), packed('wordCode', indices), packed('wordDict', dictionary)])
    blocks, head = proof_blocks(count)
    return f'''import SieveTracePeriod

/-! The final contracted graph consists of self-loops. This certificate
recovers one of the two specified blocks on the original, uncompressed trace. -/
namespace Erdos1052.SieveTerminalRings
open SieveTraceGraph SievePackedTable SieveTracePeriod SieveFiniteBlocks
abbrev V := Fin {count}

{data}
private def sel (i : ℕ) (h : Bool) := 2*i+(if h then 1 else 0)
def graph : Graph V := dense {count} (by decide) (fun i h => newDest (sel i h))
    (fun i h => wordDict (wordCode (sel i h)))

private def idAt (v : V) (h : Bool) := wordCode (sel v.val h)
private def localFacts (v : V) (h : Bool) : Prop :=
  graph.legal v h = true → graph.go v h = v ∧ graph.legal v (!h) = false ∧
    0 < idAt v h ∧ idAt v h < {len(dictionary)}
private instance (v : V) (h : Bool) : Decidable (localFacts v h) := by unfold localFacts; infer_instance
private def atIndex (i : ℕ) := ∀ h : Bool, localFacts ⟨i%{count},Nat.mod_lt _ (by decide)⟩ h
private instance (i : ℕ) : Decidable (atIndex i) := by unfold atIndex; infer_instance
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

{blocks}
private theorem local_facts (v : V) (h : Bool) : localFacts v h := by
  have p := {head} v h
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt v.isLt] using p

private def lengthAt (u : ℕ) := if u={exceptional_id} then 136 else 126
private def offsetAt (u : ℕ) := if u={exceptional_id} then {offset} else 0
private def pattern (u j : ℕ) := if u={exceptional_id} then (122780 : ℕ).testBit (j%17) else false
private def compatible (u : ℕ) : Prop :=
  0 < (wordDict u).log2 ∧ ∀ j : Fin (lengthAt u),
    (wordDict u).testBit ((offsetAt u+j.val) % (wordDict u).log2) = pattern u j.val
private instance (u : ℕ) : Decidable (compatible u) := by unfold compatible; infer_instance
private theorem dict : ∀ u : Fin {len(dictionary)}, 0 < u.val → compatible u.val := by decide

theorem obstruction (raw : ℕ → Bool) (t : Trace graph raw) :
    (∃ i, ∀ j < 126, raw (i+j) = false) ∨
    (∃ i, ∀ j < 136, raw (i+j) = (122780 : ℕ).testBit (j%17)) := by
  have loops v h live := (local_facts v h live).1
  have unique : ∀ v h k, graph.legal v h=true → graph.legal v k=true → h=k := by
    intro v h k lh lk
    have other := (local_facts v h lh).2.1
    cases h <;> cases k <;> simp_all
  let v := t.state 0
  let h := raw (t.time 0)
  let u := idAt v h
  have localBounds := (local_facts v h (t.live 0)).2.2
  have good := dict ⟨u,localBounds.2⟩ localBounds.1
  have located := find_block t loops unique (offsetAt u) (lengthAt u) (pattern u) (by
    dsimp only
    intro j
    change (decode (wordDict u)).getD ((offsetAt u+j.val) % (decode (wordDict u)).length) false = _
    rw [decoded_bit _ _ good.1]
    exact good.2 j)
  by_cases special : u={exceptional_id}
  · exact Or.inr (by simpa [lengthAt,pattern,special] using located)
  · exact Or.inl (by simpa [lengthAt,pattern,special] using located)

#print axioms obstruction
end Erdos1052.SieveTerminalRings
'''


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('catalog', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.write_text(render(json.loads(args.catalog.read_text())))
