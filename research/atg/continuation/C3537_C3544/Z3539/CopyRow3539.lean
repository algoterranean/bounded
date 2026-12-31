import Scan3378
namespace ATG.PAResearch.Z3539
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
def scanAt3539(w0 w1 w2 w3 w4 j:Nat):Nat:=match j with |0=>w0|1=>w1|2=>w2|3=>w3|_=>w4
def copyWr3539(w0 w1 w2 w3 w4 wr3 j:Nat)(patch:Bool):Nat:=
 if patch && j==3 then wr3 else scanAt3539 w0 w1 w2 w3 w4 j
def copyMv3539(m0 m3 j:Nat):Nat:=if j=0 then m0 else if j=3 then m3 else 1

-- Each finite row certificate names raw literal original historical
-- code bits. No execution or future frame is included.
def StdCopyRow3539(raw:List Bool)(q b s tr dst wr3 m0 m3:Nat)(patch:Bool):Prop:=
 ∀w1 w2 w3 w4:Nat,w1≤2→w2≤2→w3≤2→w4≤2→
 let r:=stdScan3362 s 0 tr w1 w2 w3 w4
 beValue (stdDest3362 raw q b r)=dst∧
 StdPair3362 raw (stdAction3362 q b r 5) 1∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 q b r j) (copyWr3539 tr w1 w2 w3 w4 wr3 j patch))∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 q b r (6+j)) (copyMv3539 m0 m3 j))

-- Exact original fixed O state ordinals, from A3329 full.py.
def eend3539:Nat:=60
def eskip3539:Nat:=70
def ecopy3539:Nat:=74
def copyExit3539:Nat:=80
def OCopyRows3539(raw:List Bool):Prop:=
 (∀tr,tr<2→StdCopyRow3539 raw 2202 12 eend3539 tr eend3539 0 2 1 false)∧
 StdCopyRow3539 raw 2202 12 eend3539 2 eskip3539 0 0 2 false∧
 StdCopyRow3539 raw 2202 12 eskip3539 1 ecopy3539 0 0 1 false∧
 (∀tr,tr<2→StdCopyRow3539 raw 2202 12 ecopy3539 tr ecopy3539 tr 0 2 true)∧
 StdCopyRow3539 raw 2202 12 ecopy3539 2 copyExit3539 2 1 0 true

include P in
theorem frameScan3539(q b n T row st W:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hf:Frame3370 A P q b n T row st W H V)(hs:shapeI2997 M q b n T row W)(j:Nat)(hj:j<5):
 ∃v:Nat,v≤2∧V (num M j) (H (num M j))=num M v:=by
 have hJ:=tapeLt3370 A P j hj
 obtain ⟨hH,_,hc⟩:=hf.2.2 _ hJ
 obtain ⟨v,hv,hpair⟩:=(hs.2.2 (num M j) (lt_le A _ _ hJ) ((strictPA3085 A P _ _).mpr hJ)).2 (H (num M j)) hH
 have he:=pairUnique3229 A P W _ _ _ (hc _ hH) hpair
 obtain ⟨k,hk,he'⟩:=finiteIndex2973 A P v 2 hv
 exact ⟨k,hk,he.trans he'⟩

noncomputable def copyV3539(H:A.α→A.α)(V:A.α→A.α→A.α)(wr3:Nat)(patch:Bool):A.α→A.α→A.α:=
 fun j p=>if patch=true∧j=num M 3∧p=H j then num M wr3 else V j p

-- One actual original physical transition on SAME W; actual dynamic
-- row and all write/move fields are read from the supplied source code.
include P in
theorem copyStep3539(raw:List Bool)(q b s tr dst wr3 m0 m3:Nat)(patch:Bool)
 (n T i W F:A.α)(H H':A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hdst:dst≤q+1)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hf:Frame3370 A P (num M q) (num M b) n T i (num M s) W H V)
 (htr:V (num M 0) (H (num M 0))=num M tr)
 (hTable:StdCopyRow3539 raw q b s tr dst wr3 m0 m3 patch)
 (hMove:∀j,j<5→moveI M (H (num M j)) (H' (num M j)) (num M (copyMv3539 m0 m3 j))):
 Frame3370 A P (num M q) (num M b) n T (sc M i) (num M dst) W H' (copyV3539 A P H V wr3 patch):=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨w1,h1,hv1⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 1 (by decide)
 obtain ⟨w2,h2,hv2⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 2 (by decide)
 obtain ⟨w3,h3,hv3⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 3 (by decide)
 obtain ⟨w4,h4,hv4⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 4 (by decide)
 obtain ⟨hDest,hI,hWr,hMv⟩:=hTable w1 w2 w3 w4 h1 h2 h3 h4
 let r:=num M (stdScan3362 s 0 tr w1 w2 w3 w4)
 have hS:=scan3378 A P raw q b s dst 0 tr w1 w2 w3 w4 n T i A.zero W F H V hs hdst hTrace hi hf
   (Or.inl ⟨rfl,rfl⟩) (zero_le A C _) htr hv1 hv2 hv3 hv4 hDest
 let wr:=fun j=>if patch=true∧j=num M 3 then num M wr3 else V j (H j)
 let mv:=fun j=>if j=num M 0 then num M m0 else if j=num M 3 then num M m3 else num M 1
 have hwEq(j:Nat)(hj:j<5):wr (num M j)=num M (copyWr3539 tr w1 w2 w3 w4 wr3 j patch):=by
   have hJ:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl <;> cases patch <;>
     simp [wr,copyWr3539,scanAt3539,numEq3370 A P,htr,hv1,hv2,hv3,hv4]
 have hmEq(j:Nat):mv (num M j)=num M (copyMv3539 m0 m3 j):=by by_cases h0:j=0 <;> by_cases h3:j=3 <;> simp [mv,copyMv3539,numEq3370 A P,h0,h3]
 have hFin(j:A.α)(hj:ltP A j (num M 5)):∃k:Nat,k<5∧j=num M k:=by
   obtain ⟨k,hk,he⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
   refine ⟨k,?_,he⟩
   by_contra h
   have hk':k=5:=by omega
   subst k;rw [he] at hj;exact lt_irrefl A C _ hj
 have hW:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r j) (wr j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [hwEq k hk,actionNum3362 A P]
   exact embeddedPair3362 A P raw _ _ (hWr k hk)
 have hM:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) j)) (mv j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [hmEq k,moveField3370 A P,actionNum3362 A P]
   exact embeddedPair3362 A P raw _ _ (hMv k hk)
 have hHead:∀j,ltP A j (num M 5)→moveI M (H j) (H' j) (mv j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [hmEq k];exact hMove k hk
 have hIA:pairAtI M e (actionAtI M q' b' r (num M 5)) (M).one:=by
   rw [oneNum3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hI
 have hNew:∀j p,ltP A j (num M 5)→leP A p T→
   (p=H j→copyV3539 A P H V wr3 patch j p=wr j)∧(p≠H j→copyV3539 A P H V wr3 patch j p=V j p):=by
   intro j p hj hp
   constructor
   · intro he;subst p;simp [copyV3539,wr]
   · intro he;simp [copyV3539,he]
 exact frameAdvance3370 A P q' b' n T i r e W (num M s) (num M dst) H H' wr mv V _ hf hShape hS.2.2 hS.2.1 hIA hS.1 hW hM hHead hNew

#print axioms frameScan3539
#print axioms copyStep3539
end ATG.PAResearch.Z3539
