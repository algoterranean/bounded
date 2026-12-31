import Overflow3506
import CandidateSyntax3402
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
open ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3434 ATG.PAResearch.L3426 ATG.PAResearch.L3506
local notation "J" => num M 3
local notation "K" => num M 2


-- Literal unchanged-pair rule on any genuine live row, no finite
-- table-specific action assumption. Only physical old head is written.
include P in
theorem tailRow3514(raw:List Bool)(q b:Nat)
 (n T i W F state h p:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hs:ltP A state (num M q))
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i state) W)
 (hBound:leP A h T)(hp:leP A p T)(he:p≠h)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T i K h) W):
 ((M).bit (cellAtI M (num M q) (num M b) n T i K p) W↔
  (M).bit (cellAtI M (num M q) (num M b) n T (sc M i) K p) W)∧
 ((M).bit (sc M (cellAtI M (num M q) (num M b) n T i K p)) W↔
  (M).bit (sc M (cellAtI M (num M q) (num M b) n T (sc M i) K p)) W):=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
 obtain ⟨o,_,hstU⟩:=hShape.1
 have hsB:leP A state (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hs) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have hEq:st=state:=((hstU st hst).mp hstBit).trans ((hstU state hsB).mp hSt).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hs)
 have hj:=tapeLt3370 A P 2 (by decide)
 obtain ⟨old,hold,hOld,new,hn,hNew,wr,hwr,hWr,mv,hmv,hMv,hMove,hUpdate⟩:=hwork K (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
 obtain ⟨o,_,_,hu⟩:=(hShape.2.2 K (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have hEq:old=h:=((hu old hold).mp hOld).trans ((hu h hBound).mp hHead).symm
 subst old
 exact (hUpdate p hp).2 he

#print axioms tailRow3514
end ATG.PAResearch.L3514
