import SieveForcedWalk
import Mathlib.Data.Nat.ModEq

/-! Exact contraction of the forward 128/2048 chain modulo 1001.
All table, rank and distance entries are checked in Lean. The rows record
every letter after the first choice until the next retained residue. -/
namespace Erdos1052.PrimeChainMod1001
open SieveForcedWalk
abbrev R := Fin 1001
private def m (h : Bool) : ℕ := if h then 2048 else 128
private def go (v : R) (h : Bool) : R :=
  ⟨(m h*v.val+1000)%1001,Nat.mod_lt _ (by decide)⟩
private def valid (v : R) (h : Bool) : Bool :=
  decide (v.val.Coprime 1001 ∧ (go v h).val.Coprime 1001)

private def rank (v : R) : ℕ := (2699630117572643452610890859840093252747686490778534632612335748715600463860031229330644618386088205028223656173600095824203605822852854867550495432824756400355808654196774928991269382331308754519124021173559887398663352653560379219766254009617491917770540384537466660136433480197805277433610972633818132257099358030815718244476869183043812012606515832192753594944162290716484306186457921999259873441972774491713775300375251302416588472183533278348201738785886683584780580712538188570845774116749948534719267505443881735029203281462549649729001781176128571193584889638662737875270856771698513947547751243622085955737382074775595305322363366170087454610944072515082743732922021943813391267276118635169337920534516528119627479988844042840433958480554152711202303882345680962714791551414267589688288562670728788264625552905614224640284535937577929467841729963285887271902285809753150869447231420905113907470381605848673585039586041747863029428484850121722413154717899833964566036786623759165852317239624960383799879009086261609284049746766445672725881852433986499079985762566522418461705837490933578052181911316805052488374112723650748037126041529898876259640073259578683797633702020989002925173433567232324202439894817323606783799292244265014749520090111072018500767562857494229244620439104220556699643056040363003495512104064322440272779091653914931221760593889602992989614320989159889356228002017547554868317423207897551479417101542268537952589411098743889060952371900815089915256579470252381900901717723712 >>> (5*v.val)) % 32
private def distance (v : R) : ℕ := (976145334653451969787040017218603032191662915287627786969457032692444000827968555328820494868791503730278946492648059605852814701722774699014551303770182248390424953068515640359789216667274663873833776182896638514835861239280533063149750435001082443143804721805856816517263613274110411730350066402404831395508261298385987742574662289822232734056027620401690569114977706795086699131215184301769844839270758790065684863212194658651946423123375708052406845585038592124118238861969632239682844518314045613730349283034621049462312510408071847027065619367852635609834810053045754327409963882013916009905709254816606184728618141866337852749604929950970113270492465640016892428018579536827207346203116701404795034646944648232441709273413460899265152636314582011627394511981707316151653619851718691946041501404526253402738652488248816930937808361773685681146503797614170367769664375919652580153713035728389208 >>> (3*v.val)) % 8
def anchor (v : R) : Bool := Nat.testBit 1381323333538350809805950487621302159849424860748343544081671234124833759070602729217759343065286261815852728824662929411576231601864944966662099216618421107636741712704408516041003422142620196906973245194591374398917015945340800139459782825098455134561218621167490368233075627255355433738957733494816 v.val

def row (v : R) (h : Bool) : Shortcut R :=
  match v.val with
  | 5 => if h then ⟨673,[false,false,true,true]⟩ else ⟨810,[false,false,true,true]⟩
  | 24 => if h then ⟨761,[true,true,false,true]⟩ else ⟨124,[true]⟩
  | 29 => if h then ⟨764,[true,true]⟩ else ⟨761,[true,false,true,true]⟩
  | 36 => if h then ⟨628,[false]⟩ else ⟨603,[]⟩
  | 40 => if h then ⟨997,[true,false,false]⟩ else ⟨953,[false,false,false,false,true,true]⟩
  | 47 => if h then ⟨367,[true,false,false]⟩ else ⟨36,[false,true,true]⟩
  | 57 => if h then ⟨619,[]⟩ else ⟨827,[false]⟩
  | 73 => if h then ⟨267,[true]⟩ else ⟨348,[true]⟩
  | 82 => if h then ⟨213,[false,false]⟩ else ⟨178,[false,false,true,true,true,false,false]⟩
  | 89 => if h then ⟨89,[]⟩ else ⟨0,[]⟩
  | 113 => if h then ⟨192,[]⟩ else ⟨449,[]⟩
  | 115 => if h then ⟨673,[true,false,true,true,true]⟩ else ⟨397,[true]⟩
  | 124 => if h then ⟨488,[false,false,false,true]⟩ else ⟨458,[false]⟩
  | 134 => if h then ⟨645,[true,true,false]⟩ else ⟨134,[]⟩
  | 141 => if h then ⟨488,[false,true]⟩ else ⟨29,[]⟩
  | 178 => if h then ⟨225,[true]⟩ else ⟨761,[]⟩
  | 192 => if h then ⟨290,[true,false,true]⟩ else ⟨551,[]⟩
  | 211 => if h then ⟨218,[true,true]⟩ else ⟨673,[true,false,false,false,true,true]⟩
  | 213 => if h then ⟨211,[true]⟩ else ⟨348,[false,false,false,true,true]⟩
  | 218 => if h then ⟨178,[false,true,true,true,false,false]⟩ else ⟨876,[]⟩
  | 222 => if h then ⟨348,[true,false,false,false,true,true]⟩ else ⟨178,[false,false,false,false]⟩
  | 225 => if h then ⟨348,[false]⟩ else ⟨771,[]⟩
  | 232 => if h then ⟨232,[true,true]⟩ else ⟨0,[]⟩
  | 243 => if h then ⟨628,[true]⟩ else ⟨414,[false,true,true]⟩
  | 255 => if h then ⟨579,[true,true,false]⟩ else ⟨607,[]⟩
  | 267 => if h then ⟨269,[]⟩ else ⟨141,[]⟩
  | 269 => if h then ⟨521,[true,false,true]⟩ else ⟨397,[]⟩
  | 290 => if h then ⟨673,[true,true,false,false,false,true,true]⟩ else ⟨82,[]⟩
  | 295 => if h then ⟨761,[false,true,true,true]⟩ else ⟨722,[]⟩
  | 304 => if h then ⟨575,[true]⟩ else ⟨771,[false,false,true,true]⟩
  | 320 => if h then ⟨397,[true]⟩ else ⟨491,[false,true,true]⟩
  | 346 => if h then ⟨752,[true,false,true]⟩ else ⟨243,[]⟩
  | 348 => if h then ⟨992,[]⟩ else ⟨320,[false,false]⟩
  | 367 => if h then ⟨750,[true]⟩ else ⟨906,[true,false,false]⟩
  | 372 => if h then ⟨771,[false,true,false,false,true,true]⟩ else ⟨568,[]⟩
  | 381 => if h then ⟨320,[true,true,false]⟩ else ⟨40,[true]⟩
  | 386 => if h then ⟨983,[true,true,false,false,true]⟩ else ⟨752,[false,true]⟩
  | 397 => if h then ⟨243,[]⟩ else ⟨568,[false,true,true]⟩
  | 414 => if h then ⟨24,[]⟩ else ⟨939,[]⟩
  | 425 => if h then ⟨530,[]⟩ else ⟨115,[false]⟩
  | 449 => if h then ⟨348,[false,true,true]⟩ else ⟨414,[]⟩
  | 458 => if h then ⟨113,[true]⟩ else ⟨269,[true,false,false]⟩
  | 463 => if h then ⟨386,[true,true]⟩ else ⟨906,[false,true]⟩
  | 465 => if h then ⟨491,[true,false]⟩ else ⟨983,[false,false]⟩
  | 477 => if h then ⟨920,[]⟩ else ⟨579,[true,false]⟩
  | 488 => if h then ⟨425,[]⟩ else ⟨386,[false,true,true]⟩
  | 491 => if h then ⟨563,[]⟩ else ⟨785,[]⟩
  | 498 => if h then ⟨885,[]⟩ else ⟨680,[]⟩
  | 502 => if h then ⟨124,[true]⟩ else ⟨983,[false,true,true,false,true]⟩
  | 521 => if h then ⟨827,[true,false]⟩ else ⟨621,[]⟩
  | 530 => if h then ⟨381,[false,false]⟩ else ⟨684,[false,false]⟩
  | 540 => if h then ⟨771,[true,true]⟩ else ⟨673,[false,true,true,true]⟩
  | 542 => if h then ⟨680,[true]⟩ else ⟨367,[false,false]⟩
  | 551 => if h then ⟨320,[]⟩ else ⟨722,[false,true,true]⟩
  | 554 => if h then ⟨458,[]⟩ else ⟨841,[]⟩
  | 563 => if h then ⟨502,[true,true,false]⟩ else ⟨992,[]⟩
  | 568 => if h then ⟨915,[false]⟩ else ⟨631,[]⟩
  | 575 => if h then ⟨983,[true,true,false,true]⟩ else ⟨579,[true,false,true,true]⟩
  | 579 => if h then ⟨607,[]⟩ else ⟨731,[false]⟩
  | 586 => if h then ⟨906,[true,false,false]⟩ else ⟨304,[false]⟩
  | 596 => if h then ⟨141,[true,true]⟩ else ⟨211,[]⟩
  | 603 => if h then ⟨810,[false,true,true]⟩ else ⟨554,[false]⟩
  | 607 => if h then ⟨894,[]⟩ else ⟨24,[false]⟩
  | 612 => if h then ⟨372,[true,false]⟩ else ⟨810,[true]⟩
  | 619 => if h then ⟨449,[true]⟩ else ⟨752,[false,false]⟩
  | 621 => if h then ⟨290,[false,false]⟩ else ⟨579,[false,false,true,true]⟩
  | 628 => if h then ⟨859,[]⟩ else ⟨684,[false,true,true,true,false]⟩
  | 631 => if h then ⟨997,[]⟩ else ⟨761,[true,false,true]⟩
  | 640 => if h then ⟨841,[true]⟩ else ⟨997,[true,false,false]⟩
  | 642 => if h then ⟨502,[]⟩ else ⟨540,[false,true,true]⟩
  | 645 => if h then ⟨640,[]⟩ else ⟨477,[]⟩
  | 673 => if h then ⟨927,[]⟩ else ⟨57,[]⟩
  | 680 => if h then ⟨40,[false,true,true]⟩ else ⟨953,[]⟩
  | 684 => if h then ⟨852,[true]⟩ else ⟨764,[false,true,true]⟩
  | 694 => if h then ⟨540,[true,true]⟩ else ⟨367,[false,true]⟩
  | 722 => if h then ⟨178,[]⟩ else ⟨843,[true]⟩
  | 731 => if h then ⟨906,[true,false,true]⟩ else ⟨953,[true,false,false,true,true]⟩
  | 733 => if h then ⟨684,[]⟩ else ⟨346,[false]⟩
  | 750 => if h then ⟨465,[]⟩ else ⟨904,[]⟩
  | 752 => if h then ⟨596,[true]⟩ else ⟨367,[true,false,false]⟩
  | 761 => if h then ⟨971,[]⟩ else ⟨640,[false]⟩
  | 764 => if h then ⟨810,[false]⟩ else ⟨694,[]⟩
  | 771 => if h then ⟨829,[true,true,false,false,true]⟩ else ⟨521,[false,true]⟩
  | 785 => if h then ⟨73,[]⟩ else ⟨463,[false]⟩
  | 794 => if h then ⟨463,[true,false]⟩ else ⟨530,[]⟩
  | 810 => if h then ⟨222,[]⟩ else ⟨628,[false,false]⟩
  | 827 => if h then ⟨295,[true,true]⟩ else ⟨750,[]⟩
  | 829 => if h then ⟨673,[true,false]⟩ else ⟨5,[]⟩
  | 841 => if h then ⟨733,[false]⟩ else ⟨540,[]⟩
  | 843 => if h then ⟨960,[true]⟩ else ⟨579,[true]⟩
  | 852 => if h then ⟨752,[false,false]⟩ else ⟨771,[false,false,true,false,false,true,true]⟩
  | 859 => if h then ⟨953,[true,false,false,true,true]⟩ else ⟨29,[false,true,true]⟩
  | 862 => if h then ⟨612,[]⟩ else ⟨225,[]⟩
  | 876 => if h then ⟨255,[]⟩ else ⟨918,[false]⟩
  | 885 => if h then ⟨367,[true,false,true]⟩ else ⟨628,[true]⟩
  | 894 => if h then ⟨82,[]⟩ else ⟨761,[false,false,true,true]⟩
  | 904 => if h then ⟨542,[]⟩ else ⟨596,[]⟩
  | 906 => if h then ⟨134,[true]⟩ else ⟨852,[]⟩
  | 915 => if h then ⟨47,[]⟩ else ⟨255,[false]⟩
  | 918 => if h then ⟨178,[false,true,false,false]⟩ else ⟨386,[]⟩
  | 920 => if h then ⟨218,[true,false]⟩ else ⟨642,[]⟩
  | 927 => if h then ⟨579,[true,true,false,true,true]⟩ else ⟨290,[false,false]⟩
  | 939 => if h then ⟨36,[true,true]⟩ else ⟨502,[true,false]⟩
  | 953 => if h then ⟨794,[]⟩ else ⟨862,[]⟩
  | 960 => if h then ⟨115,[]⟩ else ⟨684,[false,true,false]⟩
  | 971 => if h then ⟨621,[]⟩ else ⟨843,[false]⟩
  | 983 => if h then ⟨904,[true]⟩ else ⟨488,[false,false,false,true]⟩
  | 992 => if h then ⟨586,[]⟩ else ⟨563,[false]⟩
  | 997 => if h then ⟨498,[true]⟩ else ⟨488,[]⟩
  | _ => ⟨0,[]⟩

private def ok (v : R) (h : Bool) : Bool := valid v h && decide (rank (go v h)=rank v)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem checked : ∀ (v : R) (h : Bool),
    (valid v h=true → rank (go v h) ≤ rank v) ∧
    (ok v h=true → anchor v=false → distance (go v h)<distance v) ∧
    (anchor v=true → ok v h=true → anchor (row v h).dest=true ∧
      follows go ok (go v h) (row v h).tail (row v h).dest=true) := by decide

theorem compress (x label : ℕ → ℕ) (units : ∀ i, (x i).Coprime 247357937827)
    (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) :
    let r (t : ℕ) : R := ⟨x t % 1001,Nat.mod_lt _ (by decide)⟩
    let bits (t : ℕ) := decide (label t=2048)
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ i, anchor (r (T i))=true) ∧
      ∀ i, let t := T i
           let arc := row (r t) (bits t)
           T (i+1)=t+(arc.tail.length+1) ∧ r (T (i+1))=arc.dest ∧
             read bits t (arc.tail.length+1)=bits t :: arc.tail := by
  let r (t : ℕ) : R := ⟨x t % 1001,Nat.mod_lt _ (by decide)⟩
  let bits (t : ℕ) := decide (label t=2048)
  have dv : 1001 ∣ 247357937827 := by decide
  have cop (i : ℕ) : (r i).val.Coprime 1001 := by
    change (x i%1001).gcd 1001=1
    rw [←Nat.gcd_rec]; exact ((units i).coprime_dvd_right dv).symm
  have advance (i : ℕ) : r (i+1)=go (r i) (bits i) := by
    apply Fin.ext
    have mval : m (bits i)=label i := by
      rcases alphabet i with val|val <;> simp [m,bits,val]
    change x (i+1)%1001=(m (bits i)*(x i%1001)+1000)%1001
    rw [mval]
    have e := ((edges i).of_dvd dv).add_right 1000
    have left : (x (i+1)+1+1000)%1001 = x (i+1)%1001 := by
      rw [Nat.add_assoc]; exact Nat.add_mod_right _ _
    exact left.symm.trans (e.trans ((((Nat.mod_modEq (x i) 1001).symm).mul_left (label i)).add_right 1000))
  exact SieveForcedWalk.compress go valid rank distance anchor row
    (fun v h => (checked v h).1) ok (fun v h good eq => by simp [ok,good,eq])
    (fun v h => (checked v h).2.1) (fun v h => (checked v h).2.2) r bits advance (fun i => by
      change decide ((r i).val.Coprime 1001 ∧ (go (r i) (bits i)).val.Coprime 1001)=true
      rw [←advance i]; exact decide_eq_true ⟨cop i,cop _⟩)

#print axioms compress
end Erdos1052.PrimeChainMod1001
