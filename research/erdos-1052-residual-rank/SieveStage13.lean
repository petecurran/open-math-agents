import SieveStage11

/-! Introduce sieve prime 13 and certify every original letter. This
layer retains 107 branch vertices and 2 deterministic cycles. -/
namespace Erdos1052.SieveStage13
open SievePackedTable SieveTraceGraph SieveForcedWalk SieveFiniteBlocks
abbrev V := Fin 234
abbrev W := Fin 109
private def g : Graph V := layer SieveStage11.graph 13 (by decide)

private def rankCodeChunk (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 69475253966959126660782164965306353673124200323565366315649342866098107263376 else 69474259687486959291419990434622166746752106592454159372376933444422945315850) else (if i < 3 then 69475363969394151057768762914866962297577731382899982193775045371829249740969 else 240563169504665875241489639226971210744213515340329))
private def rankCode (i : ℕ) := (rankCodeChunk (i/64) >>> (4*(i%64)))%16

private def distCodeChunk (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 1569490946879538427831177318693657939013860405271624417352 else 1532495552286658865132009016056837391380346826775331328) else (if i < 3 then 4624799165201687800213448116062857281950131423570825216 else 81218770135288128059454762823680))
private def distCode (i : ℕ) := (distCodeChunk (i/64) >>> (3*(i%64)))%8

private def markCodeChunk (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 1341008196006400049161756635713028922151573447026154144597231069810638118467946945155388295770807886969831432420588678274830294843392 else 354789427734678444798895950316700939248403857068535043955888211072742710216826456591792857761701353931754820367622284339929764629315584) else (if i < 3 then 543652943193297606351093964723998173730993359927754754431875653623051890971695248259031051837986981663276918374537004636723701614641215 else 1667209542466622650952167768322277616405389154284743763454141685494627625454004076640))
private def markCode (i : ℕ) := (markCodeChunk (i/64) >>> (7*(i%64)))%128

private def arcDestChunk (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 4827278312646581724645882242363218955340760337693917552970959143748618119773832618014130789633683723326663735809644148115326796587808626579228171546689398 else 6317663428163091968211073157248134084819633733548509857117221016404511879828521356930373865594441662350685071915417149444722093022584058321075794899264316) else (if i < 3 then 11139522939428015720629587477075016452991849710440342010887389297221578935013571766381465652149454918194806707444103636746518328041901276799889284507467333 else 279034128984651729207471562115568726342853962165609472421651719))
private def arcDest (i : ℕ) := (arcDestChunk (i/64) >>> (8*(i%64)))%256

private def tailCodeChunk (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 75974430525460406983045661805055216885563411478720558134941149287480950800 else 908269819345238778818050685652089893475540947470590338961648297391821947393) else (if i < 3 then 4523363579944588378496155416274568786100249694447576026224087310913031372804 else 79269265992222153606850674688))
private def tailCode (i : ℕ) := (tailCodeChunk (i/64) >>> (4*(i%64)))%16

private def tailDict (i : ℕ) := (1061067555031092289 >>> (5*i))%32

private def newDestChunk (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 262194284264179439126471273832698594543804575688780929659838439190031581428277845224871614999997386016639807846940672906650299554225976 else 327180030707817041115874438727595972829226793017023191529582786647887638969054219175337598581564062835253566345526383022778842808015004) else (if i < 3 then 566103805991103065007470143377140771588072518287052158634840049715172592792109700418131361478824118657703927789035143496077794098863776 else 4149529194103741417111090005713136524666957963102090627))
private def newDest (i : ℕ) := (newDestChunk (i/64) >>> (7*(i%64)))%128

private def wordCodeChunk (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 1242954566613449687064766216965078197356527712218945173876380196095148864298945259149430061099697075971414025353291 else 11746503829184824123770209547192985484317505403902549196193607383930525990509642250625326073940452193425754442715267) else (if i < 3 then 1491350936161382871418682556629365697879248441122157147800639412564101887899048971115789538926194421224487275730148 else 3011314389302524961256126824411987216985309332))
private def wordCode (i : ℕ) := (wordCodeChunk (i/64) >>> (6*(i%64)))%64

private def wordDict (i : ℕ) := (9896911553329502627569790198636305599126826798202018732101971363323833737798326772507926290395283902977699922292705830793175106561 >>> (9*i))%512

private def sel (i : ℕ) (h : Bool) := 2*i+(if h then 1 else 0)
private def rank (v : V) := rankCode v.val
private def distance (v : V) := distCode v.val
private def anchor (v : V) := markCode v.val != 0
private def index (v : V) : W := ⟨(markCode v.val-1)%109,Nat.mod_lt _ (by decide)⟩
private def row (v : V) (h : Bool) : Shortcut V :=
  let a := sel (index v).val h
  ⟨⟨arcDest a%234,Nat.mod_lt _ (by decide)⟩,decode (tailDict (tailCode a))⟩
private def ok (v : V) (h : Bool) := g.legal v h && decide (rank (g.go v h)=rank v)
private def c := contracted g anchor row
def graph : Graph W := dense 109 (by decide) (fun i h => newDest (sel i h))
    (fun i h => wordDict (wordCode (sel i h)))

private def facts (v : V) (h : Bool) : Prop :=
    (g.legal v h=true → rank (g.go v h)≤rank v) ∧
    (ok v h=true → anchor v=false → distance (g.go v h)<distance v) ∧
    (anchor v=true → ok v h=true → anchor (row v h).dest=true ∧
      follows g.go ok (g.go v h) (row v h).tail (row v h).dest=true) ∧
    (c.legal v h=true → index (c.go v h)=graph.go (index v) h ∧ graph.legal (index v) h=true ∧
      c.word v h=graph.word (index v) h)
private instance (v : V) (h : Bool) : Decidable (facts v h) := by unfold facts; infer_instance
private def atIndex (i : ℕ) : Prop := ∀ h : Bool, facts ⟨i%234,Nat.mod_lt _ (by decide)⟩ h
private instance (i : ℕ) : Decidable (atIndex i) := by unfold atIndex; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
private theorem b0_14 : Block atIndex 0 14 := by unfold Block; decide
private theorem b14_15 : Block atIndex 14 15 := by unfold Block; decide
private theorem b0_29 : Block atIndex 0 29 :=
  join (n := 14) (m := 15) b0_14 b14_15
private theorem b29_14 : Block atIndex 29 14 := by unfold Block; decide
private theorem b43_15 : Block atIndex 43 15 := by unfold Block; decide
private theorem b29_29 : Block atIndex 29 29 :=
  join (n := 14) (m := 15) b29_14 b43_15
private theorem b0_58 : Block atIndex 0 58 :=
  join (n := 29) (m := 29) b0_29 b29_29
private theorem b58_14 : Block atIndex 58 14 := by unfold Block; decide
private theorem b72_15 : Block atIndex 72 15 := by unfold Block; decide
private theorem b58_29 : Block atIndex 58 29 :=
  join (n := 14) (m := 15) b58_14 b72_15
private theorem b87_15 : Block atIndex 87 15 := by unfold Block; decide
private theorem b102_15 : Block atIndex 102 15 := by unfold Block; decide
private theorem b87_30 : Block atIndex 87 30 :=
  join (n := 15) (m := 15) b87_15 b102_15
private theorem b58_59 : Block atIndex 58 59 :=
  join (n := 29) (m := 30) b58_29 b87_30
private theorem b0_117 : Block atIndex 0 117 :=
  join (n := 58) (m := 59) b0_58 b58_59
private theorem b117_14 : Block atIndex 117 14 := by unfold Block; decide
private theorem b131_15 : Block atIndex 131 15 := by unfold Block; decide
private theorem b117_29 : Block atIndex 117 29 :=
  join (n := 14) (m := 15) b117_14 b131_15
private theorem b146_14 : Block atIndex 146 14 := by unfold Block; decide
private theorem b160_15 : Block atIndex 160 15 := by unfold Block; decide
private theorem b146_29 : Block atIndex 146 29 :=
  join (n := 14) (m := 15) b146_14 b160_15
private theorem b117_58 : Block atIndex 117 58 :=
  join (n := 29) (m := 29) b117_29 b146_29
private theorem b175_14 : Block atIndex 175 14 := by unfold Block; decide
private theorem b189_15 : Block atIndex 189 15 := by unfold Block; decide
private theorem b175_29 : Block atIndex 175 29 :=
  join (n := 14) (m := 15) b175_14 b189_15
private theorem b204_15 : Block atIndex 204 15 := by unfold Block; decide
private theorem b219_15 : Block atIndex 219 15 := by unfold Block; decide
private theorem b204_30 : Block atIndex 204 30 :=
  join (n := 15) (m := 15) b204_15 b219_15
private theorem b175_59 : Block atIndex 175 59 :=
  join (n := 29) (m := 30) b175_29 b204_30
private theorem b117_117 : Block atIndex 117 117 :=
  join (n := 58) (m := 59) b117_58 b175_59
private theorem b0_234 : Block atIndex 0 234 :=
  join (n := 117) (m := 117) b0_117 b117_117
private theorem checked (v : V) (h : Bool) : facts v h := by
  have hit := b0_234 v h
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt v.isLt] using hit

theorem fromEvent (x label : ℕ → ℕ) (units : ∀ i, (x i).Coprime 247357937827)
    (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) :
    Nonempty (Trace graph (fun i => decide (label i=2048))) := by
  let raw (i : ℕ) := decide (label i=2048)
  have before : Nonempty (Trace SieveStage11.graph raw) := SieveStage11.fromEvent x label units alphabet edges
  obtain ⟨t⟩ := before
  let r (i : ℕ) : Fin 13 := ⟨x i%13, Nat.mod_lt _ (by decide)⟩
  have pr := SieveDyadicOrbit.project x label 247357937827 13 (by decide) (by decide) units alphabet edges
  have lifted : Trace g raw := layerTrace _ _ (by decide) raw t r pr.1 pr.2
  obtain ⟨short⟩ := contractTrace g rank distance anchor row
    (fun v h => (checked v h).1) ok (fun v h live eq => by simp [ok,live,eq])
    (fun v h => (checked v h).2.1) (fun v h => (checked v h).2.2.1) raw lifted
  exact ⟨mapTrace c graph index (fun v h => (checked v h).2.2.2) raw short⟩

#print axioms fromEvent
end Erdos1052.SieveStage13
