import Release3620
namespace ATG.PAResearch.D3604
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588 ATG.PAResearch.D3596
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open Arithmetic (beta)
noncomputable def cutBudget3628(start x h:A.α):A.α:=
 A.add start (A.add (A.mul (num M 9) x) (A.mul (num M 5) h))
noncomputable def releaseBudget3628(m:A.α):A.α:=A.add (A.add m m) (num M 4)
include P in
theorem tailLive3628(h:A.α)(p:Nat)(hp:p<4):
 ltP A (roundState3564 A P h p) (globalQ3532 A P h):=by
 have he:roundState3564 A P h p=globalCut3532 A P (tailOrd3532 A P h p):=by
   unfold roundState3564 roundOrd3532 tailOrd3532 cutMid3532
   rw [add_assoc A C]
 rw [he]
 exact (globalCutRange3532 A P h _ (tailRange3532 A P h p hp).2).2
include P in
theorem releaseReserve3628(start x h m i T:A.α)
 (hi:leP A i (cutBudget3628 A P start x h))
 (hT:leP A (A.add (cutBudget3628 A P start x h) (releaseBudget3628 A P m)) T):
 leP A (baseCleanEnd3604 A P (sc M (sc M i)) m) T∧ltP A i T:=by
 have hm:=add_mono_left A C _ _ (releaseBudget3628 A P m) hi
 rw [add_comm A C (releaseBudget3628 A P m) i,add_comm A C (releaseBudget3628 A P m) (cutBudget3628 A P start x h)] at hm
 have hb:leP A (A.add i (releaseBudget3628 A P m)) T:=le_trans A C _ _ _ hm hT
 have hClean:leP A (baseCleanEnd3604 A P (sc M (sc M i)) m) T:=by
   rw [releaseTime3620 A P]
   exact hb
 have hp:ltP A A.zero (releaseBudget3628 A P m):=by
   unfold releaseBudget3628
   exact lt_le_trans A C _ _ _ (numeralLt3532 A P 0 4 (by decide)) (add_ge_right A C _ _)
 have hi':ltP A i (A.add i (releaseBudget3628 A P m)):=by
   have hh:=add_lt_mono_left A C A.zero (releaseBudget3628 A P m) i hp
   rw [(C).add0] at hh
   exact hh
 exact ⟨hClean,lt_le_trans A C _ _ _ hi' hb⟩
#print axioms tailLive3628
#print axioms releaseReserve3628

include P in
theorem actualSignedCutoff3628(h q B n T start e W F m ip h4 x D:A.α)
 (hTrace:PrefixGood3253 A P q B n T T e W F)(hqEq:q=globalQ3532 A P h)
 (hTables:∀j,ltP A j h→∀parity:Bool,(∃z,j=A.add (A.mul (num M 2) z) (num M (if parity then 1 else 0)))→
   InitTables3596 A P q B e W j parity∧BlockTables3580 A P q B e W j parity∧TailTables3588 A P q B e W j (roundState3564 A P (A.succ j) 0) parity)
 (hRel:∀parity:Bool,ReleaseTables3620 A P q B e W h D parity)
 (hReject:∀parity:Bool,FinalTable3604 A P q B e W h parity false)
 (hm:leP A (num M 2) m)
 (hReserve:leP A (A.add (cutBudget3628 A P start x h) (releaseBudget3628 A P m)) T)
 (hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hip:leP A ip (sc M n))(hh4:leP A h4 T)
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q B n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ m)))
 (hTail:∀p,ltP A (A.succ m) p→leP A p T→zeroBits3548 A P W (cellAtI M q B n T start (num M 1) p))
 (hScratch:∀p,leP A p T→zeroBits3548 A P W (cellAtI M q B n T start (num M 3) p))
 (hInit:RoundFrame3596 A P q B n T start start W (roundState3564 A P A.zero 0) x ip A.zero h4 false):
 ∃a b c d,HistBody3604 A P h x m a b c d∧
 let i:=A.add start (beta E c d h)
 leP A i (cutBudget3628 A P start x h)∧
 (leP A (A.succ (A.succ x)) (A.succ (ATG.PAResearch.L3321.powRun A P m h))→
   leP A (A.add i (releaseBudget3628 A P m)) T∧
   ReleaseFrame3620 A P q B n T start (A.add i (releaseBudget3628 A P m)) W D ip h4)∧
 (¬leP A (A.succ (A.succ x)) (A.succ (ATG.PAResearch.L3321.powRun A P m h))→
   leP A (sc M i) T∧(M).bit (stateAtI M q B n T (sc M i) (sc M q)) W):=by
 have hb:leP A (cutBudget3628 A P start x h) T:=le_trans A C _ _ _ (add_ge_left A _ _) hReserve
 obtain ⟨a,b,c,d,hHist,hStages,hThreshold,_⟩:=actualCutRounds3604 A P h q B n T start e W F m ip A.zero h4 x hTrace hqEq hTables hm hb hX hM hip (zero_le A C _) hh4 hBase hLeft hRight hInit
 let i:=A.add start (beta E c d h)
 have hAt:leP A i (cutBudget3628 A P start x h):=
   allStageTimeBound3596 A P h a b c d x m start (cutBudget3628 A P start x h) hm hHist.1 hHist.2.1 hHist.2.2 (le_refl A C _) h (le_refl A C _)
 obtain ⟨parity,hParity,hFrame⟩:=hStages h (le_refl A C _)
 have hLive(p:Nat)(hp:p<4):ltP A (roundState3564 A P h p) q:=hqEq.symm ▸ tailLive3628 A P h p hp
 obtain ⟨hClean,hi⟩:=releaseReserve3628 A P start x h m i T hAt hReserve
 have hOne:leP A (sc M A.zero) T:=by
   rw [scEq3005 A P A.zero]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr (zero_le A C m))) hM
 refine ⟨a,b,c,d,hHist,hAt,?_,?_⟩
 · intro hAllow
   have hz:=hThreshold.mpr hAllow
   rw [hz] at hFrame
   have hRelease:=actualRelease3620 A P q B n T start i e W F h m D ip h4 parity hTrace (hRel parity) (hLive 0 (by decide)) (hLive 1 (by decide)) (hLive 2 (by decide)) (hLive 3 (by decide)) hClean hM hip hh4 hBase hLeft hRight hTail hScratch hFrame
   rw [releaseTime3620 A P] at hRelease hClean
   exact ⟨hClean,hRelease⟩
 · intro hDeny
   have hne:beta E a b h≠A.zero:=fun he=>hDeny (hThreshold.mp he)
   have hpos:= (zero_or_pos A C (beta E a b h)).resolve_left hne
   exact ⟨by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi,
      finalReject3604 A P q B n T start i e W F h (beta E a b h) ip A.zero h4 parity hTrace (hReject parity) (hLive 0 (by decide)) hi hOne hpos hFrame⟩
#print axioms actualSignedCutoff3628
end ATG.PAResearch.D3604
