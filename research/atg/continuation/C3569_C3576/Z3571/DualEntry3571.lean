import ActualErase3571
namespace ATG.PAResearch.Z3571
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def entryWr3571(w0 w1 w2 w3 w4 j:Nat):Nat:=
 if j=1 then 0 else if j=2 then 2 else scanAt3539 w0 w1 w2 w3 w4 j
def entryMv3571(j:Nat):Nat:=if j=2 then 2 else 1
-- The genuine original terminal cleanup row for every physical scan of other lanes.
def OEntryRows3571(raw:List Bool):Prop:=
 ∀w0 w2 w3 w4:Nat,w0≤2→w2≤2→w3≤2→w4≤2→
 let r:=stdScan3362 clearCapBack3563 0 w0 2 w2 w3 w4
 beValue (stdDest3362 raw 2202 12 r)=interpreterStart3563∧
 StdPair3362 raw (stdAction3362 2202 12 r 5) 1∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 2202 12 r j) (entryWr3571 w0 2 w2 w3 w4 j))∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 2202 12 r (6+j)) (entryMv3571 j))
noncomputable def entryDualV3571(H:A.α→A.α)(V:A.α→A.α→A.α):A.α→A.α→A.α:=
 fun j p=>if j=num M 1∧p=H j then A.zero else if j=num M 2∧p=H j then num M 2 else V j p
include P in
theorem actualDualEntry3571(raw:List Bool)(n T i W F:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hf:Frame3370 A P (num M 2202) (num M 12) n T i (num M clearCapBack3563) W H V)
 (htr:V (num M 1) (H (num M 1))=num M 2)(hTable:OEntryRows3571 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.succ i) (num M interpreterStart3563) W
   (atHead3555 A P H 2 (A.succ (H (num M 2)))) (entryDualV3571 A P H V):=by
 let q':=num M 2202
 let b':=num M 12
 let e:=embedWord2973 A raw
 let H':=atHead3555 A P H 2 (A.succ (H (num M 2)))
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨w0,h0,hv0⟩:=frameScan3539 A P q' b' n T i (num M clearCapBack3563) W H V hf hShape 0 (by decide)
 obtain ⟨w2,h2,hv2⟩:=frameScan3539 A P q' b' n T i (num M clearCapBack3563) W H V hf hShape 2 (by decide)
 obtain ⟨w3,h3,hv3⟩:=frameScan3539 A P q' b' n T i (num M clearCapBack3563) W H V hf hShape 3 (by decide)
 obtain ⟨w4,h4,hv4⟩:=frameScan3539 A P q' b' n T i (num M clearCapBack3563) W H V hf hShape 4 (by decide)
 obtain ⟨hDest,hI,hWr,hMv⟩:=hTable w0 w2 w3 w4 h0 h2 h3 h4
 let r:=num M (stdScan3362 clearCapBack3563 0 w0 2 w2 w3 w4)
 have hS:=scan3378 A P raw 2202 12 clearCapBack3563 interpreterStart3563 0 w0 2 w2 w3 w4 n T i A.zero W F H V
   (by decide) (by decide) hTrace hi hf (Or.inl ⟨rfl,rfl⟩) (zero_le A C _) hv0 htr hv2 hv3 hv4 hDest
 let w:=fun j=>if j=num M 1 then A.zero else if j=num M 2 then num M 2 else V j (H j)
 have hwEq(j:Nat)(hj:j<5):w (num M j)=num M (entryWr3571 w0 2 w2 w3 w4 j):=by
   have hJ:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl <;>
     simp [w,entryWr3571,scanAt3539,numEq3370 A P,hv0,hv2,hv3,hv4] <;> rfl
 have hFin(j:A.α)(hj:ltP A j (num M 5)):∃k:Nat,k<5∧j=num M k:=by
   obtain ⟨k,hk,he⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
   refine ⟨k,?_,he⟩
   by_contra h
   have hk':k=5:=by omega
   subst k;rw [he] at hj;exact lt_irrefl A C _ hj
 have hW:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r j) (w j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [hwEq k hk,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ (hWr k hk)
 have hM:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) j)) (laneMv3555 A P entryMv3571 j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [laneMvExact3555 A P entryMv3571 k hk,moveField3370 A P,actionNum3362 A P]
   exact embeddedPair3362 A P raw _ _ (hMv k hk)
 have hHead:∀j,ltP A j (num M 5)→moveI M (H j) (H' j) (laneMv3555 A P entryMv3571 j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [laneMvExact3555 A P entryMv3571 k hk]
   by_cases he:k=2
   · subst k;simp [H',atHead3555,entryMv3571]
     exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
   · simp [H',atHead3555,entryMv3571,numEq3370 A P,he]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hIA:pairAtI M e (actionAtI M q' b' r (num M 5)) (M).one:=by
   rw [oneNum3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hI
 have hNew:∀j p,ltP A j (num M 5)→leP A p T→
   (p=H j→entryDualV3571 A P H V j p=w j)∧(p≠H j→entryDualV3571 A P H V j p=V j p):=by
   intro j p hj hp
   constructor
   · intro he;subst p;simp [entryDualV3571,w]
   · intro he;simp [entryDualV3571,he]
 have hf':=frameAdvance3370 A P q' b' n T i r e W (num M clearCapBack3563) (num M interpreterStart3563) H H' w (laneMv3555 A P entryMv3571) V _ hf hShape hS.2.2 hS.2.1 hIA hS.1 hW hM hHead hNew
 rw [scEq3005 A P] at hf'
 exact hf'
#print axioms actualDualEntry3571
end ATG.PAResearch.Z3571
