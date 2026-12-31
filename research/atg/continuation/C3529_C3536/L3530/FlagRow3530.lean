import PaidCap3530
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 0

-- Actual flag0 remains zero at its selected physical head.
def FlagZero3530(q b n T row W h:A.α):Prop:=
 (M).bit (headAtI M q b n T row J h) W∧
 pairAtI M W (cellAtI M q b n T row J h) (num M 0)
def StdFlagQuiet3530(raw:List Bool)(q b s:Nat):Prop:=
 ∀a w1 w2 w3 w4:Nat,a≤3→w1≤2→w2≤2→w3≤2→w4≤2→
 let r:=stdScan3362 s a 0 w1 w2 w3 w4
 StdPair3362 raw (stdAction3362 q b r 0) 0∧
 StdPair3362 raw (stdAction3362 q b r 6) 1

include P in
theorem flagQuietRow3530(raw:List Bool)(q b s:Nat)(hs:s<q)
 (n T i W F h:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(ho:leP A h T)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T i W h)
 (hTable:StdFlagQuiet3530 raw q b s):
 FlagZero3530 A P (num M q) (num M b) n T (sc M i) W h:=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 let S:=num M s
 have hSL:ltP A S q':=numLt3362 A P s q hs
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
 obtain ⟨p,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
 obtain ⟨old,hold,hOld,hVal⟩:=hread.1
 obtain ⟨p,_,_,hu⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 0 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 0 (by decide)))).1
 have he:old=h:=((hu old hold).mp hOld).trans ((hu h ho).mp hFlag.1).symm
 subst old
 have he:w0=num M 0:=pairUnique3229 A P W _ _ _ hVal hFlag.2
 subst w0
 obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
 subst a;subst w1;subst w2;subst w3;subst w4
 let r:=stdScan3362 s aa 0 v1 v2 v3 v4
 have hScan:scanRowI M S (num M aa) (num M 0) (num M v1) (num M v2) (num M v3) (num M v4)=num M r:=scanNum3362 A P s aa 0 v1 v2 v3 v4
 rw [hScan] at hwork
 obtain ⟨hW,hM⟩:=hTable aa v1 v2 v3 v4 haa hv1 hv2 hv3 hv4
 have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M 0):=by
  rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
 have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M 1):=by
  rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
 obtain ⟨new,_,hNew,hm,hCells⟩:=chosenWork3330 A P q' b' n T i (num M r) e W J h (num M 0) (num M 1)
  (tapeLt3370 A P 0 (by decide)) hShape hwork ho hFlag.1 hwr hmv
 have he:new=h:=moveUnique3269 A P _ _ _ _ hm (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 subst new
 exact ⟨hNew,(hCells h ho).1 rfl⟩

#print axioms flagQuietRow3530
end ATG.PAResearch.L3530
