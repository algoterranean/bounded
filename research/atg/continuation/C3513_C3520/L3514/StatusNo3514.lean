import StatusFlag3514
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.PAResearch.L3426 ATG.PAResearch.L3506 ATG.PAResearch.L3434
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
local notation "K" => num M 3

-- Every historical integrated state5 row with flag bit1 leads
-- to global NO, independent of all four other work scans.
def StdStatusNo3514(raw:List Bool)(q b:Nat):Prop:=
 ∀a w1 w2 w3 w4:Nat,a≤3→w1≤2→w2≤2→w3≤2→w4≤2→
 beValue (stdDest3362 raw q b (stdScan3362 5 a 1 w1 w2 w3 w4))=q+1

include P in
theorem statusNo3514(raw:List Bool)(q b:Nat)(hq:5<q)
 (n T i W F h:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hh:leP A h T)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M 5)) W)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T i (num M 0) h) W)
 (hFlag:pairAtI M W (cellAtI M (num M q) (num M b) n T i (num M 0) h) (num M 1))
 (hTable:StdStatusNo3514 raw q b):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M i) (num M (q+1))) W:=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 let S:=num M 5
 have hSL:ltP A S q':=numLt3362 A P 5 q hq
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
 obtain ⟨p,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
 obtain ⟨old,hold,hOld,hVal⟩:=hread.1
 obtain ⟨p,_,_,hu⟩:=(hShape.2.2 (num M 0) (lt_le A _ _ (tapeLt3370 A P 0 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 0 (by decide)))).1
 have he:old=h:=((hu old hold).mp hOld).trans ((hu h hh).mp hHead).symm
 subst old
 have he:w0=num M 1:=pairUnique3229 A P W _ _ _ hVal hFlag
 subst w0
 obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
 subst a;subst w1;subst w2;subst w3;subst w4
 let r:=stdScan3362 5 aa 1 v1 v2 v3 v4
 have hScan:scanRowI M S (num M aa) (num M 1) (num M v1) (num M v2) (num M v3) (num M v4)=num M r:=scanNum3362 A P 5 aa 1 v1 v2 v3 v4
 have hrBound:=scanBound3237 A P S q' (num M aa) (num M 1) (num M v1) (num M v2) (num M v3) (num M v4) hSL ha hw0 hw1 hw2 hw3 hw4
 rw [hScan] at hnext hrBound
 have hD:=hTable aa v1 v2 v3 v4 haa hv1 hv2 hv3 hv4
 have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
  have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
 have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
 obtain ⟨st,hst,hstBit,hBits⟩:=hnext
 have hActual:destRel3229 A P q' b' e W (num M r) st:=⟨by rw [←scEq3005 A P];exact hst,
  fun j hj=>hBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
 have hEq:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M (q+1)) hTrace.static hTrace.static hrBound hActual
  (embeddedDest3362 A P raw W q b r (q+1) (le_refl _) hRank hD)
 exact hEq ▸ hstBit

#print axioms statusNo3514
end ATG.PAResearch.L3514
