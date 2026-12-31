import PaidRoster3594
import SpentEnvelope3530
import LeastWitness3498
import AllPrefix3339
import WitnessWidthRigidity3498
namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3321
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Exact rejected prefix of actual historical Val, indexed by zero-based ordinal.
def Rejected3602(F j:A.α):Prop:=∀k,ltP A k j→¬Check A P rawCheckD (rawEnv A F (A.succ k))

include P in
theorem rejectedSucc3602(F j:A.α)(h:Rejected3602 A P F j)
 (hCurrent:¬Check A P rawCheckD (rawEnv A F (A.succ j))):
 Rejected3602 A P F (A.succ j):=by
 intro k hk
 rcases (le_lt_or_eq A C _ _).mp ((lt_succ_le A C _ _).mp hk) with hlt|he
 · exact h k hlt
 · subst k;exact hCurrent

include P in
theorem exhaustRejected3602(F n j width:A.α)(hF:(M).length F=A.succ n)
 (hEx:ExhaustWidth3498 A P (A.succ j) width n)(h:Rejected3602 A P F (A.succ j)):
 ¬NumericSat A P F:=by
 rintro ⟨x,hVal⟩
 have hd:=historicalWitnessWidth3498 A P F x n hF hVal
 have hr:ltP A A.zero x∧ltP A x (powRun A P (twoA A) (A.succ n)):=
   (candidateDomainRange3498 A P x n).mp hd
 obtain ⟨k,hk⟩:=(zero_or_succ A C x).resolve_left (((strictPA3085 A P _ _).mpr hr.1).2.symm)
 have hb:ltP A k (A.succ j):=by
   apply (succLt3498 A P _ _).mp
   rw [←hk,hEx.2.2.1]
   exact hr.2
 exact h k hb (hk ▸ hVal)

def SignedTerminal3602(F q b n T row W:A.α):Prop:=
 ((M).bit (stateAtI M q b n T row q) W∧NumericSat A P F)∨
 ((M).bit (stateAtI M q b n T row (A.succ q)) W∧¬NumericSat A P F)

def SignedRoster3602(F j q b n T W fh total start B:A.α):Prop:=
 ∃row,leP A row (A.add start (A.mul j B))∧
   (SignedTerminal3602 A P F q b n T row W∨
    (Rejected3602 A P F j∧∃width ip remain,A.add j remain=total∧Ready3594 A P q b n T row W (A.succ j) width ip fh total remain))

-- Free [q,b,n,T,W,fh,total,start,B,F]; prepend j, then row.
def signedEnv3602(A:Arithmetic.{0})(q b n T W fh total start B F:A.α):A.Env:=
 fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then W else
   if j=5 then fh else if j=6 then total else if j=7 then start else if j=8 then B else F

-- Under the additional witness/ordinal binder [a,row,j,q,b,n,T,W,fh,total,start,B,F].
def signedValMap3602:TS:=fun k=>if k=0 then .var 0 else .var 12
def signedRejectMap3602:TS:=fun k=>if k=0 then .succ (.var 0) else .var 12
def signedSatD3602:DFormula:=.ex (substF signedValMap3602 valD3498)
def signedRejectD3602:DFormula:=.all (.imp (dlt (.var 0) (.var 2)) (.neg (substF signedRejectMap3602 valD3498)))

def signedTerminalD3602:DFormula:=dor
 (dand (bitD (.var 6) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.var 0) (.var 2))) signedSatD3602)
 (dand (bitD (.var 6) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.var 0) (.succ (.var 2)))) (.neg signedSatD3602))

def signedRosterCoreD3602:DFormula:=.ex (dand (dle (.var 0) (.add (.var 9) (.mul (.var 1) (.var 10))))
 (dor signedTerminalD3602
  (dand signedRejectD3602
    (.ex (.ex (.ex (dand (.eq (.add (.var 4) (.var 0)) (.var 11))
      (substF rosterReadySub3594 readyD3594))))))))
def signedRosterD3602:DFormula:=.imp (dle (.var 0) (.var 7)) signedRosterCoreD3602

theorem signedValExact3602(F j q b n T W fh total start B row a:A.α):
 feval E (Arithmetic.push a (Arithmetic.push row (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F))))
   (substF signedValMap3602 valD3498)↔Check A P rawCheckD (rawEnv A F a):=by
 rw [Arithmetic.substF_eval]
 have he:Arithmetic.envT E (Arithmetic.push a (Arithmetic.push row (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F)))) signedValMap3602=
   Arithmetic.push a (fun _=>F):=by
   funext k;rcases k with _|k <;> rfl
 rw [he];exact valExact3498 A P F a

theorem signedRejectExact3602(F j q b n T W fh total start B row:A.α):
 feval E (Arithmetic.push row (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F))) signedRejectD3602↔Rejected3602 A P F j:=by
 unfold signedRejectD3602 Rejected3602
 apply forall_congr';intro k
 change (feval E _ (dlt _ _)→¬feval E _ (substF signedRejectMap3602 valD3498))↔_
 rw [Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
 have he:Arithmetic.envT E (Arithmetic.push k (Arithmetic.push row (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F)))) signedRejectMap3602=
   Arithmetic.push (A.succ k) (fun _=>F):=by
   funext l;rcases l with _|l <;> rfl
 rw [he]
 exact imp_congr Iff.rfl (not_congr (valExact3498 A P F (A.succ k)))

theorem signedSatExact3602(F j q b n T W fh total start B row:A.α):
 feval E (Arithmetic.push row (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F))) signedSatD3602↔NumericSat A P F:=by
 unfold signedSatD3602 NumericSat
 apply exists_congr;intro a
 exact signedValExact3602 A P F j q b n T W fh total start B row a

theorem signedTerminalExact3602(F j q b n T W fh total start B row:A.α):
 feval E (Arithmetic.push row (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F))) signedTerminalD3602↔SignedTerminal3602 A P F q b n T row W:=by
 unfold signedTerminalD3602 SignedTerminal3602
 rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,
   bitD_internal E H Q,stateTExact3346 A P,signedSatExact3602 A P]
 change (_∧_∨_∧¬feval E _ signedSatD3602)↔_
 rw [signedSatExact3602 A P];rfl

theorem signedRosterReadyEnv3602(F j q b n T W fh total start B row width ip remain:A.α):
 Arithmetic.envT E (Arithmetic.push remain (Arithmetic.push ip (Arithmetic.push width (Arithmetic.push row
   (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F)))))) rosterReadySub3594=
 readyEnv3594 A q b n T row W (A.succ j) width ip fh total remain:=by
 funext k
 unfold Arithmetic.envT rosterReadySub3594
 by_cases h:k<11
 · have hJ:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
 · have h0:k≠0:=by omega
   have h1:k≠1:=by omega
   have h2:k≠2:=by omega
   have h3:k≠3:=by omega
   have h4:k≠4:=by omega
   have h5:k≠5:=by omega
   have h6:k≠6:=by omega
   have h7:k≠7:=by omega
   have h8:k≠8:=by omega
   have h9:k≠9:=by omega
   have h10:k≠10:=by omega
   simp only [readyEnv3594,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,if_false]
   rfl

theorem signedRosterExact3602(F j q b n T W fh total start B:A.α):
 feval E (Arithmetic.push j (signedEnv3602 A q b n T W fh total start B F)) signedRosterD3602↔
 (leP A j total→SignedRoster3602 A P F j q b n T W fh total start B):=by
 unfold signedRosterD3602
 change (feval E _ (dle _ _)→feval E _ signedRosterCoreD3602)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold signedRosterCoreD3602 SignedRoster3602
 apply exists_congr;intro row
 rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
 apply and_congr Iff.rfl
 rw [Arithmetic.dor_eval,signedTerminalExact3602 A P,Arithmetic.dand_eval,signedRejectExact3602 A P]
 apply or_congr Iff.rfl
 apply and_congr Iff.rfl
 apply exists_congr;intro width
 apply exists_congr;intro ip
 apply exists_congr;intro remain
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,signedRosterReadyEnv3602 A P,readyExact3594 A P]
 rfl
#print axioms rejectedSucc3602
#print axioms exhaustRejected3602
#print axioms signedValExact3602
#print axioms signedRejectExact3602
#print axioms signedSatExact3602
#print axioms signedTerminalExact3602
#print axioms signedRosterReadyEnv3602
#print axioms signedRosterExact3602
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem signedRosterInduction3602(F q b n T W fh total start B width0 ip0:A.α)
 (hInit:Ready3594 A P q b n T start W (A.succ A.zero) width0 ip0 fh total total)
 (hAll:leP A (A.add start (A.mul total B)) T)
 (hStep:∀j row width ip remain,ltP A j total→A.add j remain=total→
   Rejected3602 A P F j→Ready3594 A P q b n T row W (A.succ j) width ip fh total remain→leP A (A.add row B) T→
   ∃r,leP A r (A.add row B)∧(SignedTerminal3602 A P F q b n T r W∨
    (Rejected3602 A P F (A.succ j)∧∃width' ip' pred,A.add (A.succ j) pred=total∧Ready3594 A P q b n T r W (A.succ (A.succ j)) width' ip' fh total pred))):
 ∀j,leP A j total→SignedRoster3602 A P F j q b n T W fh total start B:=by
 let ρ:=signedEnv3602 A q b n T W fh total start B F
 have hb:feval E (Arithmetic.push A.zero ρ) signedRosterD3602:=(signedRosterExact3602 A P F A.zero q b n T W fh total start B).mpr (fun _=>by
    refine ⟨start,?_,Or.inr ⟨(fun k hk=>False.elim (not_lt_zero A C _ hk)),width0,ip0,total,zero_add A C _,hInit⟩⟩
    rw [zero_mul A C,(C).add0];exact le_refl A C _)
 have hs:∀j,feval E (Arithmetic.push j ρ) signedRosterD3602→feval E (Arithmetic.push (A.succ j) ρ) signedRosterD3602:=by
   intro j hj
   apply (signedRosterExact3602 A P F (A.succ j) q b n T W fh total start B).mpr
   intro hsj
   have hjlt:ltP A j total:=(succ_le_lt A C _ _).mp hsj
   obtain ⟨row,hrow,hBranch⟩:=(signedRosterExact3602 A P F j q b n T W fh total start B).mp hj (lt_le A _ _ hjlt)
   have hEnd:leP A (A.add row B) (A.add start (A.mul (A.succ j) B)):=by
     rw [succ_mul A C,←add_assoc A C]
     exact addMono3594 A P _ _ _ _ hrow (le_refl A C _)
   have hT:leP A (A.add row B) T:=le_trans A C _ _ _ hEnd (le_trans A C _ _ _
       (add_mono_left A C _ _ _ (by rw [mul_comm A C (A.succ j) B,mul_comm A C total B];exact mul_mono_left A C _ _ _ hsj)) hAll)
   rcases hBranch with hTerm|⟨hRejected,width,ip,remain,hCount,hReady⟩
   · exact ⟨row,le_trans A C _ _ _ (add_ge_left A _ _) hEnd,Or.inl hTerm⟩
   · obtain ⟨r,hr,h⟩:=hStep j row width ip remain hjlt hCount hRejected hReady hT
     exact ⟨r,le_trans A C _ _ _ hr hEnd,h⟩
 intro j hj
 exact (signedRosterExact3602 A P F j q b n T W fh total start B).mp
   (expanded_induction A C signedRosterD3602 ρ hb hs j) hj

#print axioms signedRosterInduction3602
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.Z3339 PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem signedPaidAdvance3602(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m T W fh total:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12)
 (h35:35<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hExFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hExNo:StdStatusNo3514 raw q b)
 (hQuiet0:∀s∈[22,27],StdQuietTape3538 raw q b s 0 true)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35)
 (hQuiet4:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 4 true)
 (j row width ip remain:A.α)(hj:ltP A j total)(hCount:A.add j remain=total)
 (hRejected:Rejected3602 A P F j)
 (hReady:Ready3594 A P (N q) (N b) (A.mul (N 3) m) T row W (A.succ j) width ip fh total remain)
 (hEnd:leP A (A.add row (stepBudget3594 A P total (A.mul (N 3) m) m)) T):
 let n:=A.mul (N 3) m
 ∃r,leP A r (A.add row (stepBudget3594 A P total n m))∧(SignedTerminal3602 A P F (N q) (N b) n T r W∨
    (Rejected3602 A P F (A.succ j)∧∃width' ip' pred,A.add (A.succ j) pred=total∧Ready3594 A P (N q) (N b) n T r W (A.succ (A.succ j)) width' ip' fh total pred)):=by
 dsimp only
 let n:=A.mul (N 3) m
 have hHead:@RawHead3331 M F m:=by
   unfold RawHead3331
   rw [actual_suc A P,numNV3085 A P,←scEq3005 A P]
   exact ⟨hF,hFM⟩
 have hmPos:ltP A A.zero m:=by
   obtain ⟨k,rfl⟩:=(zero_or_succ A C m).resolve_left hNon
   exact succ_pos A C _
 have hVal:=rawCheck_iff_global3339 A P F (A.succ j) m hHead hmPos
 rcases zero_or_succ A C remain with hz|⟨pred,he⟩
 · rw [hz,(C).add0] at hCount
   exact False.elim (lt_irrefl A C _ (hCount ▸ hj))
 subst remain
 obtain ⟨hRow,hWN,hip,hRCount,hCandidate,hBase,hCHead,hWH,hFlag,hCap,hTape,hBlank,hMeasured⟩:=hReady
 have hW:(M).length (A.succ j)=sc M width:=by rw [scEq3005 A P];exact hCandidate
 have hWM:(M).bit width (A.succ j):=actual_last_bit A P _ _ hCandidate
 have hWidth:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact succMono3594 A P _ _ hWN) hm
 obtain ⟨hCapEnd,hBudget,hMore,hBound⟩:=stepHorizon3594 A P row j width ip m total n T (lt_le A _ _ hj) hWN hip hEnd
 obtain ⟨r,hLo,hHi,hEarlier,hCase⟩:=
   paidCandidateStep3586 A P raw q b inside outside states F m (A.succ j) width T row ip W fh total pred j hNon hF hFM hGrammar hW hWM
    hTrace hMachine hInner hClose hShort hOpenStates hWidth hip hTape hCHead hBase hCapEnd hCount hCapTable hOther
    hFlag8 hFlag10 hFlag12 hBudget (by omega) hOutside hSeal hRewind hEcho hFinal
    hNo hQuiet hQuietSeal0 hQuietSeal3 hQuietSeal4 hf hp hm hFlag hWH hBase.2.2.1 hBlank hMeasured hCap
    h35 hWN hMore hOne hZero hRight hE1 hE0 hER hWidthTable hOverflow hGrow hE28 hE35 hExFlag hExNo
    hQuiet0 hQ22 hQ28 hQ35 hQuiet4
 have hLarger:leP A (sc M (sc M (sc M (A.add r width)))) (A.add row (stepBudget3594 A P total n m)):=by
   apply le_trans A C _ _ _ ?_ hBound
   simp only [scEq3005 A P]
   exact succMono3594 A P _ _ (succMono3594 A P _ _ (succMono3594 A P _ _ (addMono3594 A P _ _ _ _ hHi (le_refl A C _))))
 rcases hCase with ⟨hYes,hSt⟩|⟨hNeg,hSt,hNext⟩
 · have hr:leP A r (A.add row (stepBudget3594 A P total n m)):=by
     apply le_trans A C _ _ _ (add_ge_left A _ _)
     have hS:leP A (A.add r width) (sc M (sc M (sc M (A.add r width)))):=by
        simp only [scEq3005 A P]
        exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _)))
     exact le_trans A C _ _ _ hS hLarger
   exact ⟨r,hr,Or.inl (Or.inl ⟨hSt,⟨A.succ j,hVal.mpr hYes⟩⟩)⟩
 · have hRej:=rejectedSucc3602 A P F j hRejected (fun h=>hNeg (hVal.mp h))
   rcases hNext with ⟨r',width',ip',_,hr',hW',hCan',hip',hBase',hCHead',hTape',hWH',hM',hB',hFlag',hCap'⟩|⟨hEx,hExSt⟩
   · have hrMax:=le_trans A C _ _ _ hr' hLarger
     have hCount':A.add (A.succ j) pred=total:=by rwa [succ_add A C,←(C).addS]
     have hPred:leP A pred total:=by rw [←hCount'];exact add_ge_right A C _ _
     exact ⟨r',hrMax,Or.inr ⟨hRej,width',ip',pred,hCount',le_trans A C _ _ _ hrMax hEnd,hW',hip',hPred,hCan',hBase',hCHead',hWH',hFlag',hCap',hTape',hB',hM'⟩⟩
   · have hQ:N (q+1)=A.succ (N q):=numSucc2973 A P q
     have hNoSat:=exhaustRejected3602 A P F n j width (by rwa [scEq3005 A P] at hF) hEx hRej
     exact ⟨sc M (sc M (sc M (A.add r width))),hLarger,Or.inl (Or.inr ⟨hQ ▸ hExSt,hNoSat⟩)⟩
#print axioms signedPaidAdvance3602
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem actualSignedRoster3602(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m T W fh total:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12)
 (h35:35<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hExFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hExNo:StdStatusNo3514 raw q b)
 (hQuiet0:∀s∈[22,27],StdQuietTape3538 raw q b s 0 true)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35)
 (hQuiet4:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 4 true)

 (start width0 ip0:A.α)
 (hInit:Ready3594 A P (N q) (N b) (A.mul (N 3) m) T start W (A.succ A.zero) width0 ip0 fh total total)
 (hAll:leP A (A.add start (A.mul total (stepBudget3594 A P total (A.mul (N 3) m) m))) T):
 ∀j,leP A j total→SignedRoster3602 A P F j (N q) (N b) (A.mul (N 3) m) T W fh total start (stepBudget3594 A P total (A.mul (N 3) m) m):=by
 apply signedRosterInduction3602 A P F _ _ _ _ _ _ _ _ _ _ _ hInit hAll
 exact signedPaidAdvance3602 A P raw q b inside outside states F m T W fh total hNon hF hFM hGrammar hTrace
   hMachine hInner hClose hShort hOpenStates hCapTable hOther hFlag8 hFlag10 hFlag12 h35 hOutside hSeal hRewind hEcho hFinal
   hNo hQuiet hQuietSeal0 hQuietSeal3 hQuietSeal4 hf hp hm hOne hZero hRight hE1 hE0 hER hWidthTable hOverflow hGrow hE28 hE35
   hExFlag hExNo hQuiet0 hQ22 hQ28 hQ35 hQuiet4
#print axioms actualSignedRoster3602
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem signedSpentRosterExit3602(raw:List Bool)(q b:Nat)(hq:35<q)
 (F m T W fh total start:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hCapTable:StdCapConsume3522 raw q b)(hSpent:StdCapRow3402 raw q b 10 2 5 2 1)
 (hOther:StdCapOther3530 raw q b)(hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)
 (hRoster:SignedRoster3602 A P F total (N q) (N b) (A.mul (N 3) m) T W fh total start (stepBudget3594 A P total (A.mul (N 3) m) m))
 (hAll:leP A (A.add start (A.mul (A.succ total) (stepBudget3594 A P total (A.mul (N 3) m) m))) T):
 let n:=A.mul (N 3) m
 let B:=stepBudget3594 A P total n m
 ∃r,leP A r (A.add start (A.mul (A.succ total) B))∧
   (SignedTerminal3602 A P F (N q) (N b) n T r W∨
    ((M).bit (stateAtI M (N q) (N b) n T r (N 5)) W∧FlagZero3530 A P (N q) (N b) n T r W fh∧
     CapTape3522 A P (N q) (N b) n T r W total A.zero∧Rejected3602 A P F total)):=by
 dsimp only
 let n:=A.mul (N 3) m
 let B:=stepBudget3594 A P total n m
 obtain ⟨row,hrow,hBranch⟩:=hRoster
 have hEnd:leP A (A.add row B) (A.add start (A.mul (A.succ total) B)):=by
   rw [succ_mul A C,←add_assoc A C]
   exact addMono3594 A P _ _ _ _ hrow (le_refl A C _)
 rcases hBranch with hTerm|⟨hRejected,width,ip,remain,hCount,hReady⟩
 · exact ⟨row,le_trans A C _ _ _ (add_ge_left A _ _) hEnd,Or.inl hTerm⟩
 · have he:remain=A.zero:=add_cancel_left A C _ _ _ (hCount.trans ((C).add0 _).symm)
   subst remain
   obtain ⟨hRow,hWN,hip,hRem,hCandidate,hBase,hCHead,hWH,hFlag,hCap,hTape,hBlank,hMeasured⟩:=hReady
   have hWidth:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact succMono3594 A P _ _ hWN) hm
   have hw:leP A width T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
   have hT:leP A (A.add row B) T:=le_trans A C _ _ _ hEnd hAll
   obtain ⟨hCapEnd,hBudget,hMore,hBound⟩:=stepHorizon3594 A P row total width ip m total n T (le_refl A C _) hWN hip hT
   have hSeek:ltP A (seekRow3530 A row total) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
      (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hCapEnd))
   have hEx:=spentEnvelope3530 A P raw q b (by omega) n T row W F ip total (sc M width) width fh hTrace hSeek hip hp hWidth hw hf
     hCap hBase hCHead hWH hFlag hCapTable hSpent hOther hFlag8 hFlag10
   have hP:leP A (A.succ (seekRow3530 A row total)) (paidRow3530 A row total):=by
     unfold paidRow3530 pivotRow3530
     exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
   have hPaid:leP A (paidRow3530 A row total) (testBound3594 A P row total width ip m):=by
     unfold testBound3594 testEntry3522
     exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))))))
   have hTestGe:leP A (testBound3594 A P row total width ip m) (sc M (sc M (sc M (A.add (testBound3594 A P row total width ip m) width)))):=by
     simp only [scEq3005 A P]
     exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _))))
   have hLocal:leP A (A.succ (seekRow3530 A row total)) (A.add row B):=
     le_trans A C _ _ _ hP (le_trans A C _ _ _ hPaid (le_trans A C _ _ _ hTestGe hBound))
   exact ⟨A.succ (seekRow3530 A row total),le_trans A C _ _ _ hLocal hEnd,Or.inr ⟨hEx.1.1,hEx.2.2.2,hEx.2.1,hRejected⟩⟩
#print axioms signedSpentRosterExit3602
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

open ATG.PAResearch.L3321
include P in
theorem fullSignedRosterTerminal3602(F q b n T W fh total start B last:A.α)
 (hLast:A.succ last=powRun A P (twoA A) (A.succ n))(hPay:leP A last total)
 (hRoster:SignedRoster3602 A P F total q b n T W fh total start B):
 ∃row,leP A row (A.add start (A.mul total B))∧SignedTerminal3602 A P F q b n T row W:=by
 obtain ⟨row,hr,hBranch⟩:=hRoster
 rcases hBranch with hTerm|⟨_,width,ip,remain,hCount,hReady⟩
 · exact ⟨row,hr,hTerm⟩
 · have hDomain:CandidateDomain3498 A P (A.succ total) n:=⟨width,hReady.2.1,hReady.2.2.2.2.1⟩
   have hlt:=((candidateDomainRange3498 A P _ _).mp hDomain).2
   rw [←hLast] at hlt
   exact False.elim (lt_not_le A C _ _ hlt (succMono3594 A P _ _ hPay))
#print axioms fullSignedRosterTerminal3602
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.L3321
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem actualFullPaidStage3602(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m T W fh total:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12)
 (h35:35<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hExFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hExNo:StdStatusNo3514 raw q b)
 (hQuiet0:∀s∈[22,27],StdQuietTape3538 raw q b s 0 true)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35)
 (hQuiet4:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 4 true)

 (start width0 ip0:A.α)
 (hInit:Ready3594 A P (N q) (N b) (A.mul (N 3) m) T start W (A.succ A.zero) width0 ip0 fh total total)
 (hAll:leP A (A.add start (A.mul total (stepBudget3594 A P total (A.mul (N 3) m) m))) T)
 (last:A.α)
 (hLast:A.succ last=powRun A P (twoA A) (A.succ (A.mul (N 3) m)))(hPay:leP A last total):
 ∃row,leP A row (A.add start (A.mul total (stepBudget3594 A P total (A.mul (N 3) m) m)))∧
  SignedTerminal3602 A P F (N q) (N b) (A.mul (N 3) m) T row W:=by
 have hRoster:=actualSignedRoster3602 A P raw q b inside outside states F m T W fh total hNon hF hFM hGrammar hTrace
   hMachine hInner hClose hShort hOpenStates hCapTable hOther hFlag8 hFlag10 hFlag12 h35 hOutside hSeal hRewind hEcho hFinal
   hNo hQuiet hQuietSeal0 hQuietSeal3 hQuietSeal4 hf hp hm hOne hZero hRight hE1 hE0 hER hWidthTable hOverflow hGrow hE28 hE35
   hExFlag hExNo hQuiet0 hQ22 hQ28 hQ35 hQuiet4 start width0 ip0 hInit hAll total (le_refl A C _)
 exact fullSignedRosterTerminal3602 A P F (N q) (N b) (A.mul (N 3) m) T W fh total start
   (stepBudget3594 A P total (A.mul (N 3) m) m) last hLast hPay hRoster
#print axioms actualFullPaidStage3602
end ATG.PAResearch.L3554
