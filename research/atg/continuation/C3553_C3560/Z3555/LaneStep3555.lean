import CopyRow3539
namespace ATG.PAResearch.Z3555
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def allWr3555(w0 w1 w2 w3 w4 wr lane j:Nat)(patch:Bool):Nat:=
 if patch && j==lane then wr else scanAt3539 w0 w1 w2 w3 w4 j
-- Universal raw row certificate conditioned on a scan at any one lane.
-- Destination and every actual write/move are explicit historical bits.
def StdLaneRow3555(raw:List Bool)(q b s lane tr dst wrLane wr:Nat)(patch:Bool)(mv:Nat→Nat):Prop:=
 ∀w0 w1 w2 w3 w4:Nat,w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
 scanAt3539 w0 w1 w2 w3 w4 lane=tr→
 let r:=stdScan3362 s 0 w0 w1 w2 w3 w4
 beValue (stdDest3362 raw q b r)=dst∧
 StdPair3362 raw (stdAction3362 q b r 5) 1∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 q b r j) (allWr3555 w0 w1 w2 w3 w4 wr wrLane j patch))∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 q b r (6+j)) (mv j))

def laneMoves3555(j0 m0 j1 m1 j:Nat):Nat:=if j=j0 then m0 else if j=j1 then m1 else 1
def wipeRight3555:Nat:=80
def wipeData3555:Nat:=90
def wipeBack3555:Nat:=94
def codeBack3555:Nat:=99
def capBack3555:Nat:=103
def OCleanupRows3555(raw:List Bool):Prop:=
 StdLaneRow3555 raw 2202 12 wipeRight3555 0 2 wipeData3555 0 0 false (laneMoves3555 0 2 3 1)∧
 (∀v,v<2→StdLaneRow3555 raw 2202 12 wipeData3555 0 v wipeData3555 0 0 true (laneMoves3555 0 2 3 1))∧
 StdLaneRow3555 raw 2202 12 wipeData3555 0 2 wipeBack3555 0 0 true (laneMoves3555 0 0 3 1)∧
 StdLaneRow3555 raw 2202 12 wipeBack3555 0 0 wipeBack3555 0 0 true (laneMoves3555 0 0 3 1)∧
 StdLaneRow3555 raw 2202 12 wipeBack3555 0 2 codeBack3555 0 0 true (fun _=>1)∧
 (∀v,v<2→StdLaneRow3555 raw 2202 12 codeBack3555 3 v codeBack3555 3 0 false (laneMoves3555 3 0 0 1))∧
 StdLaneRow3555 raw 2202 12 codeBack3555 3 2 capBack3555 3 0 false (laneMoves3555 1 0 4 2)

noncomputable def laneV3555(H:A.α→A.α)(V:A.α→A.α→A.α)(lane wr:Nat)(patch:Bool):A.α→A.α→A.α:=
 fun j p=>if patch=true∧j=num M lane∧p=H j then num M wr else V j p
noncomputable def laneMv3555(mv:Nat→Nat):A.α→A.α:=fun j=>
 if j=num M 0 then num M (mv 0) else if j=num M 1 then num M (mv 1) else if j=num M 2 then num M (mv 2) else if j=num M 3 then num M (mv 3) else num M (mv 4)
include P in
theorem laneMvExact3555(mv:Nat→Nat)(j:Nat)(hj:j<5): laneMv3555 A P mv (num M j)=num M (mv j):=by
 have h:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
 rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [laneMv3555,numEq3370 A P]

include P in
theorem laneStep3555(raw:List Bool)(q b s lane tr dst wrLane wr:Nat)(patch:Bool)(mv:Nat→Nat)
 (n T i W F:A.α)(H H':A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hdst:dst≤q+1)(hLane:lane<5)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hf:Frame3370 A P (num M q) (num M b) n T i (num M s) W H V)
 (htr:V (num M lane) (H (num M lane))=num M tr)
 (hTable:StdLaneRow3555 raw q b s lane tr dst wrLane wr patch mv)
 (hMove:∀j,j<5→moveI M (H (num M j)) (H' (num M j)) (num M (mv j))):
 Frame3370 A P (num M q) (num M b) n T (sc M i) (num M dst) W H' (laneV3555 A P H V wrLane wr patch):=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨w0,h0,hv0⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 0 (by decide)
 obtain ⟨w1,h1,hv1⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 1 (by decide)
 obtain ⟨w2,h2,hv2⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 2 (by decide)
 obtain ⟨w3,h3,hv3⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 3 (by decide)
 obtain ⟨w4,h4,hv4⟩:=frameScan3539 A P q' b' n T i (num M s) W H V hf hShape 4 (by decide)
 have hscan:scanAt3539 w0 w1 w2 w3 w4 lane=tr:=by
   have he:lane=0∨lane=1∨lane=2∨lane=3∨lane=4:=by omega
   rcases he with rfl|rfl|rfl|rfl|rfl
   · exact numInj2981 A P (hv0.symm.trans htr)
   · exact numInj2981 A P (hv1.symm.trans htr)
   · exact numInj2981 A P (hv2.symm.trans htr)
   · exact numInj2981 A P (hv3.symm.trans htr)
   · exact numInj2981 A P (hv4.symm.trans htr)
 obtain ⟨hDest,hI,hWr,hMv⟩:=hTable w0 w1 w2 w3 w4 h0 h1 h2 h3 h4 hscan
 let r:=num M (stdScan3362 s 0 w0 w1 w2 w3 w4)
 have hS:=scan3378 A P raw q b s dst 0 w0 w1 w2 w3 w4 n T i A.zero W F H V hs hdst hTrace hi hf
   (Or.inl ⟨rfl,rfl⟩) (zero_le A C _) hv0 hv1 hv2 hv3 hv4 hDest
 let w:=fun j=>if patch=true∧j=num M wrLane then num M wr else V j (H j)
 have hwEq(j:Nat)(hj:j<5):w (num M j)=num M (allWr3555 w0 w1 w2 w3 w4 wr wrLane j patch):=by
   have hJ:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl <;> cases patch <;>
     simp [w,allWr3555,scanAt3539,numEq3370 A P,hv0,hv1,hv2,hv3,hv4] <;> split <;> simp_all
 have hFin(j:A.α)(hj:ltP A j (num M 5)):∃k:Nat,k<5∧j=num M k:=by
   obtain ⟨k,hk,he⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
   refine ⟨k,?_,he⟩
   by_contra h
   have hk':k=5:=by omega
   subst k;rw [he] at hj;exact lt_irrefl A C _ hj
 have hW:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r j) (w j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [hwEq k hk,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ (hWr k hk)
 have hM:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) j)) (laneMv3555 A P mv j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [laneMvExact3555 A P mv k hk,moveField3370 A P,actionNum3362 A P]
   exact embeddedPair3362 A P raw _ _ (hMv k hk)
 have hHead:∀j,ltP A j (num M 5)→moveI M (H j) (H' j) (laneMv3555 A P mv j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [laneMvExact3555 A P mv k hk];exact hMove k hk
 have hIA:pairAtI M e (actionAtI M q' b' r (num M 5)) (M).one:=by
   rw [oneNum3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hI
 have hNew:∀j p,ltP A j (num M 5)→leP A p T→
   (p=H j→laneV3555 A P H V wrLane wr patch j p=w j)∧(p≠H j→laneV3555 A P H V wrLane wr patch j p=V j p):=by
   intro j p hj hp
   constructor
   · intro he;subst p;simp [laneV3555,w]
   · intro he;simp [laneV3555,he]
 exact frameAdvance3370 A P q' b' n T i r e W (num M s) (num M dst) H H' w (laneMv3555 A P mv) V _ hf hShape hS.2.2 hS.2.1 hIA hS.1 hW hM hHead hNew

#print axioms laneMvExact3555
#print axioms laneStep3555
end ATG.PAResearch.Z3555
