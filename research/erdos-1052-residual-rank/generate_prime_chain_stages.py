"""Emit independently verified finite residue graph layers for Lean."""
from argparse import ArgumentParser
from pathlib import Path
from forward_prime_chain_graph import product, contract

project = Path(__file__).resolve().parent

def packed(name, values):
    width = max(1,max(values).bit_length())
    per_chunk = min(64, max(1, 4096//width))
    chunks = [sum(x << (width*j) for j,x in enumerate(values[i:i+per_chunk]))
              for i in range(0,len(values),per_chunk)]
    def tree(chunks, left):
        if len(chunks)==1:
            return str(chunks[0])
        half = len(chunks)//2
        return f'(if i < {left+half} then {tree(chunks[:half],left)} else {tree(chunks[half:],left+half)})'
    if len(chunks)==1:
        return f'private def {name} (i : ℕ) := ({chunks[0]} >>> ({width}*i))%{2**width}\n'
    return (f'private def {name}Chunk (i : ℕ) : ℕ :=\n  {tree(chunks,0)}\n'
            f'private def {name} (i : ℕ) := ({name}Chunk (i/{per_chunk}) >>> ({width}*(i%{per_chunk})))%{2**width}\n')

def enc(word):
    return (1<<len(word)) + sum(bit<<j for j,bit in enumerate(word))

def proof_blocks(n):
    lines = []
    def visit(start, length):
        name = f'b{start}_{length}'
        if length<=24:
            lines.append(f'private theorem {name} : Block atIndex {start} {length} := by unfold Block; decide')
        else:
            m=length//2
            a,b=visit(start,m),visit(start+m,length-m)
            lines.append(f'private theorem {name} : Block atIndex {start} {length} :=\n'
                         f'  join (n := {m}) (m := {length-m}) {a} {b}')
        return name
    head=visit(0,n)
    return '\n'.join(lines),head

def render(prime,prev,graph,data):
    new,ranks,dists,dense,shorts,count=data
    size=len(graph)
    K=len(new)
    ix={v:i for i,v in enumerate(dense)}
    dest=[0 if e is None else e[0]+1 for row in new for e in row]
    words=[1 if e is None else enc(e[1]) for row in new for e in row]
    uniq=sorted(set(words))
    wordix={w:i for i,w in enumerate(uniq)}
    arc_dest=[0 if (v,h) not in shorts else shorts[v,h][0] for v in dense for h in range(2)]
    tails=[1 if (v,h) not in shorts else enc(shorts[v,h][1]) for v in dense for h in range(2)]
    tail_uniq=sorted(set(tails))
    ti={w:i for i,w in enumerate(tail_uniq)}
    tables='\n'.join([
        packed('rankCode',ranks),packed('distCode',dists),packed('markCode',[ix.get(i,-1)+1 for i in range(size)]),
        packed('arcDest',arc_dest),packed('tailCode',[ti[w] for w in tails]),packed('tailDict',tail_uniq),
        packed('newDest',dest),packed('wordCode',[wordix[w] for w in words]),packed('wordDict',uniq),
    ])
    blocks,head=proof_blocks(size)
    prefix='SieveDyadicOrbit.initial' if prev is None else f'SieveStage{prev}.graph'
    ready='⟨SieveDyadicOrbit.initialTrace _⟩' if prev is None else f'SieveStage{prev}.fromEvent x label units alphabet edges'
    mod=f'SieveStage{prime}'
    imp='SievePackedTable' if prev is None else f'SieveStage{prev}'
    code=f'''import {imp}

/-! Introduce sieve prime {prime} and certify every original letter. This
layer retains {count} branch vertices and {K-count} deterministic cycles. -/
namespace Erdos1052.{mod}
open SievePackedTable SieveTraceGraph SieveForcedWalk SieveFiniteBlocks
abbrev V := Fin {size}
abbrev W := Fin {K}
private def g : Graph V := layer {prefix} {prime} (by decide)

{tables}
private def sel (i : ℕ) (h : Bool) := 2*i+(if h then 1 else 0)
private def rank (v : V) := rankCode v.val
private def distance (v : V) := distCode v.val
private def anchor (v : V) := markCode v.val != 0
private def index (v : V) : W := ⟨(markCode v.val-1)%{K},Nat.mod_lt _ (by decide)⟩
private def row (v : V) (h : Bool) : Shortcut V :=
  let a := sel (index v).val h
  ⟨⟨arcDest a%{size},Nat.mod_lt _ (by decide)⟩,decode (tailDict (tailCode a))⟩
private def ok (v : V) (h : Bool) := g.legal v h && decide (rank (g.go v h)=rank v)
private def c := contracted g anchor row
def graph : Graph W := dense {K} (by decide) (fun i h => newDest (sel i h))
    (fun i h => wordDict (wordCode (sel i h)))

private def facts (v : V) (h : Bool) : Prop :=
    (g.legal v h=true → rank (g.go v h)≤rank v) ∧
    (ok v h=true → anchor v=false → distance (g.go v h)<distance v) ∧
    (anchor v=true → ok v h=true → anchor (row v h).dest=true ∧
      follows g.go ok (g.go v h) (row v h).tail (row v h).dest=true) ∧
    (c.legal v h=true → index (c.go v h)=graph.go (index v) h ∧ graph.legal (index v) h=true ∧
      c.word v h=graph.word (index v) h)
private instance (v : V) (h : Bool) : Decidable (facts v h) := by unfold facts; infer_instance
private def atIndex (i : ℕ) : Prop := ∀ h : Bool, facts ⟨i%{size},Nat.mod_lt _ (by decide)⟩ h
private instance (i : ℕ) : Decidable (atIndex i) := by unfold atIndex; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
{blocks}
private theorem checked (v : V) (h : Bool) : facts v h := by
  have hit := {head} v h
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt v.isLt] using hit

theorem fromEvent (x label : ℕ → ℕ) (units : ∀ i, (x i).Coprime 247357937827)
    (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) :
    Nonempty (Trace graph (fun i => decide (label i=2048))) := by
  let raw (i : ℕ) := decide (label i=2048)
  have before : Nonempty (Trace {prefix} raw) := {ready}
  obtain ⟨t⟩ := before
  let r (i : ℕ) : Fin {prime} := ⟨x i%{prime}, Nat.mod_lt _ (by decide)⟩
  have pr := SieveDyadicOrbit.project x label 247357937827 {prime} (by decide) (by decide) units alphabet edges
  have lifted : Trace g raw := layerTrace _ _ (by decide) raw t r pr.1 pr.2
  obtain ⟨short⟩ := contractTrace g rank distance anchor row
    (fun v h => (checked v h).1) ok (fun v h live eq => by simp [ok,live,eq])
    (fun v h => (checked v h).2.1) (fun v h => (checked v h).2.2.1) raw lifted
  exact ⟨mapTrace c graph index (fun v h => (checked v h).2.2.2) raw short⟩

#print axioms fromEvent
end Erdos1052.{mod}
'''
    (project/(mod+'.lean')).write_text(code)
    print(mod,size,K,len(code),flush=True)

if __name__=='__main__':
    primes = [7,11,13,17,19,23,29,31,37]
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('last_prime', type=int, choices=primes)
    args = parser.parse_args()
    parent = [[(0,bytes([0])),(0,bytes([1]))]]
    previous = None
    for prime in primes:
        graph=product(parent,prime)
        data=contract(graph)
        render(prime,previous,graph,data)
        parent=data[0]
        previous=prime
        if prime==args.last_prime:
            break
