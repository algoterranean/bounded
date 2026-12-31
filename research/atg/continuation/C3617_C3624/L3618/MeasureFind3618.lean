import MeasureRow3618
import CandidateErase3618
namespace ATG.PAResearch.L3618
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
open Arithmetic (feval teval)

def FindMeasure3618(q b n T row W head ip:A.α):Prop:=
 (M).bit (stateAtI M q b n T row (N 9)) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (N 3) head) W∧
 Measured3394 A P q b n T row n W

include P in
theorem findMeasureStep3618(raw:List Bool)(q b:Nat)(hq:11<q)
 (n T row W F p ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)(hp:ltP A p n)
 (hB:FindMeasure3618 A P (N q) (N b) n T row W (sc M p) ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 1 9 1 0 1):
 FindMeasure3618 A P (N q) (N b) n T (sc M row) W p ip:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hSize:leP A (A.succ n) T:=by rwa [←scEq3005 A P]
 have hBits:=hB.2.2.2.1 p hp
 have hRead:pairAtI M W (cellAtI M (N q) (N b) n T row (N 3) (sc M p)) (N 1):=by
   rw [scEq3005 A P];exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,hBits.1,hBits.2⟩)
 have hMove:moveI M (sc M p) p (N 0):=Or.inl ⟨rfl,Or.inr rfl⟩
 have hIM:inputMoveI M ip ip (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hP:leP A (sc M p) T:=by
   rw [scEq3005 A P];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize)
 obtain ⟨hs,hi',hh,_,hw,hk⟩:=measureStep3618 A P raw q b 9 a 1 9 1 0 1 (by omega) (by omega)
   n T row ip ip (sc M p) p W F hTrace hi hP hip hB.1 hB.2.1 hSym hB.2.2.1 hRead (hTable a ha) hMove hIM
 refine ⟨hs,hi',hh,restoredTransport3394 A P _ _ _ _ _ _ _ hB.2.2.2 hSize ?_⟩
 intro z hz
 by_cases he:z=sc M p
 · subst z;exact pairBits3269 A P W W _ _ (N 1) hRead hw
 · exact hk z hz he

include P in
theorem findMeasureExit3618(raw:List Bool)(q b:Nat)(hq:11<q)
 (n T row W F ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hB:FindMeasure3618 A P (N q) (N b) n T row W A.zero ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 2 11 2 2 1):
 (M).bit (stateAtI M (N q) (N b) n T (sc M row) (N 11)) W∧
 (M).bit (inputAtI M (N q) (N b) n T (sc M row) ip) W∧
 (M).bit (headAtI M (N q) (N b) n T (sc M row) (N 3) (sc M A.zero)) W∧
 Measured3394 A P (N q) (N b) n T (sc M row) n W:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hSize:leP A (A.succ n) T:=by rwa [←scEq3005 A P]
 have hMarker:=hB.2.2.2.2.1
 have hRead:pairAtI M W (cellAtI M (N q) (N b) n T row (N 3) A.zero) (N 2):=Or.inr (Or.inr ⟨rfl,hMarker.1,hMarker.2⟩)
 have hMove:moveI M A.zero (sc M A.zero) (N 2):=Or.inr (Or.inr ⟨rfl,rfl⟩)
 have hIM:inputMoveI M ip ip (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hs,hi',hh,_,hw,hk⟩:=measureStep3618 A P raw q b 9 a 2 11 2 2 1 (by omega) (by omega)
   n T row ip ip A.zero (sc M A.zero) W F hTrace hi (zero_le A C _) hip hB.1 hB.2.1 hSym hB.2.2.1 hRead (hTable a ha) hMove hIM
 refine ⟨hs,hi',hh,restoredTransport3394 A P _ _ _ _ _ _ _ hB.2.2.2 hSize ?_⟩
 intro z hz
 by_cases he:z=A.zero
 · subst z;exact pairBits3269 A P W W _ _ (N 2) hRead hw
 · exact hk z hz he

#print axioms findMeasureStep3618
#print axioms findMeasureExit3618

open ATG.PAResearch.L3554
def findMeasureD3618:DFormula:=dand
 (bitD (.var 5) (stateT3346 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (nTerm3101 9)))
 (dand (bitD (.var 5) (inputT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 9)))
  (dand (bitD (.var 5) (headT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 8)))
   (dand (.all (.imp (dlt (.var 0) (.var 3))
       (oneBitsD3346 (.var 6) (cellT3386 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0))))))
    (dand (twoBitsD3346 (.var 5) (cellT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
     (twoBitsD3346 (.var 5) (cellT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 2))))))))

theorem findMeasureExact3618(q b n T row W x width head ip:A.α):
 feval E (clearPrefixEnv3610 A q b n T row W x width head ip) findMeasureD3618↔
 FindMeasure3618 A P q b n T row W head ip:=by
 unfold findMeasureD3618 FindMeasure3618 Measured3394
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,
   bitD_internal E H Q,headTExact3386 A P,twoBitsExact3346 A P,cellTExact3386 A P,twoBitsExact3346 A P,cellTExact3386 A P]
 simp only [Arithmetic.teval,clearPrefixEnv3610,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr ?_ Iff.rfl
 apply forall_congr';intro p
 change (feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
 rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,cellTExact3386 A P]
 rfl

def findScanD3618:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF clearScanMap3610 findMeasureD3618)))

theorem findScanExact3618(k width q b n T start W x ip:A.α):
 feval E (Arithmetic.push k (clearScanEnv3610 A width q b n T start W x ip)) findScanD3618↔
 (leP A k width→∃h,A.add k h=width∧FindMeasure3618 A P q b n T (A.add start k) W h ip):=by
 unfold findScanD3618
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h _) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval]
 have he:Arithmetic.envT E (Arithmetic.push h (Arithmetic.push k (clearScanEnv3610 A width q b n T start W x ip))) clearScanMap3610=
   clearPrefixEnv3610 A q b n T (A.add start k) W x width h ip:=by
   funext j
   unfold Arithmetic.envT clearScanMap3610
   by_cases hj:j<9
   · have hJ:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8:=by omega
     rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
   · have h0:j≠0:=by omega
     have h1:j≠1:=by omega
     have h2:j≠2:=by omega
     have h3:j≠3:=by omega
     have h4:j≠4:=by omega
     have h5:j≠5:=by omega
     have h6:j≠6:=by omega
     have h7:j≠7:=by omega
     have h8:j≠8:=by omega
     simp only [clearPrefixEnv3610,h0,h1,h2,h3,h4,h5,h6,h7,h8,if_false]
     rfl
 rw [he,findMeasureExact3618 A P]
 rfl

include P in
theorem findMeasureAt3618(raw:List Bool)(q b:Nat)(hq:11<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width n)(hn:leP A (sc M n) T)
 (hBase:FindMeasure3618 A P (N q) (N b) n T start W width ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 1 9 1 0 1)
 (k:A.α)(hk:leP A k width):
 ∃h,A.add k h=width∧FindMeasure3618 A P (N q) (N b) n T (A.add start k) W h ip:=by
 let ρ:=clearScanEnv3610 A width (N q) (N b) n T start W x ip
 have hb:feval E (Arithmetic.push A.zero ρ) findScanD3618:=(findScanExact3618 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by
   refine ⟨width,zero_add A C _,?_⟩;rwa [(C).add0])
 have hs:∀k,feval E (Arithmetic.push k ρ) findScanD3618→feval E (Arithmetic.push (A.succ k) ρ) findScanD3618:=by
   intro k hk
   apply (findScanExact3618 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k width:=(succ_le_lt A C _ _).mp hK
   obtain ⟨h,he,hF⟩:=(findScanExact3618 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   rcases zero_or_succ A C h with hz|⟨p,hp⟩
   · rw [hz,(C).add0] at he;exact False.elim (lt_irrefl A C _ (he ▸ hlt))
   subst h
   have hP:ltP A p n:=by
     apply (succ_le_lt A C _ _).mp
     apply le_trans A C _ _ _ _ hSize
     rw [←he];exact add_ge_right A C _ _
   have hi:ltP A (A.add start k) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hNext:=findMeasureStep3618 A P raw q b hq n T (A.add start k) W F p ip hTrace hi hip hn hP
      (by rw [scEq3005 A P];exact hF) hTable
   refine ⟨p,by rwa [succ_add A C,←(C).addS],?_⟩
   rw [(C).addS,←scEq3005 A P]
   exact hNext
 exact (findScanExact3618 A P _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C findScanD3618 ρ hb hs k) hk
#print axioms findMeasureExact3618
#print axioms findScanExact3618
#print axioms findMeasureAt3618

include P in
theorem findMeasureAll3618(raw:List Bool)(q b:Nat)(hq:11<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width n)(hn:leP A (sc M n) T)
 (hBase:FindMeasure3618 A P (N q) (N b) n T start W width ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 1 9 1 0 1)
 (hExit:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 2 11 2 2 1):
 let row:=sc M (A.add start width)
 (M).bit (stateAtI M (N q) (N b) n T row (N 11)) W∧
 (M).bit (inputAtI M (N q) (N b) n T row ip) W∧
 (M).bit (headAtI M (N q) (N b) n T row (N 3) (sc M A.zero)) W∧
 Measured3394 A P (N q) (N b) n T row n W:=by
 obtain ⟨h,he,hF⟩:=findMeasureAt3618 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hn hBase hTable width (le_refl A C _)
 have hz:h=A.zero:=add_cancel_left A C _ _ _ (he.trans ((C).add0 _).symm)
 subst h
 exact findMeasureExit3618 A P raw q b hq n T (A.add start width) W F ip hTrace hEnd hip hn hF hExit
#print axioms findMeasureAll3618
end ATG.PAResearch.L3618
