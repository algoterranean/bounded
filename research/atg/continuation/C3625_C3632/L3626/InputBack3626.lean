import MeasureFind3618
namespace ATG.PAResearch.L3626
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

open ATG.PAResearch.L3618 ATG.PAResearch.L3554


def InputBack3626(q b n T row W ip:A.α):Prop:=
 (M).bit (stateAtI M q b n T row (N 19)) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (N 2) A.zero) W∧
 pairAtI M W (cellAtI M q b n T row (N 2) A.zero) (N 0)

include P in
theorem inputBackStep3626(raw:List Bool)(q b:Nat)(hq:21<q)
 (n T row W F p:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hp:leP A (sc M p) (sc M n))
 (hB:InputBack3626 A P (N q) (N b) n T row W (sc M p))
 (hTable:∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 19 a 0 19 0 1 0):
 InputBack3626 A P (N q) (N b) n T (sc M row) W p:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n (sc M p) F hp
 have ha0:0<a:=by
   by_contra hn
   have he:a=0:=by omega
   subst a
   rcases hSym with ⟨h,_⟩|⟨_,he⟩|⟨j,hj,hl,hj',he|he⟩
   · rw [scEq3005 A P] at h;exact (C).noZero _ h
   · exact (by decide : (0:Nat)≠3) ((numEq3370 A P 0 3).mp he)
   · exact (by decide : (0:Nat)≠1) ((numEq3370 A P 0 1).mp (he.2.trans (oneNum3370 A P)))
   · exact (by decide : (0:Nat)≠2) ((numEq3370 A P 0 2).mp he.2)
 have hMove:moveI M A.zero A.zero (N 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hIM:inputMoveI M (sc M p) p (N 0) (sc M n):=Or.inl ⟨rfl,Or.inr rfl⟩
 obtain ⟨hs,hIn,hh,_,hw,_⟩:=verifyStep3410 A P raw q b 19 a 0 19 0 1 0 (by omega) (by omega)
   n T row (sc M p) p A.zero A.zero W F hTrace hi (zero_le A C _) hp hB.1 hB.2.1 hSym hB.2.2.1 hB.2.2.2 (hTable a ha0 ha) hMove hIM
 exact ⟨hs,hIn,hh,hw⟩

include P in
theorem inputBackExit3626(raw:List Bool)(q b:Nat)(hq:21<q)
 (n T row W F:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)
 (hB:InputBack3626 A P (N q) (N b) n T row W A.zero)
 (hTable:StdVerifyRow3410 raw q b 19 0 0 21 0 1 1):
 (M).bit (stateAtI M (N q) (N b) n T (sc M row) (N 21)) W∧
 (M).bit (inputAtI M (N q) (N b) n T (sc M row) A.zero) W∧
 (M).bit (headAtI M (N q) (N b) n T (sc M row) (N 2) A.zero) W∧
 pairAtI M W (cellAtI M (N q) (N b) n T (sc M row) (N 2) A.zero) (N 0):=by
 have hSym:inputSymbolI M n A.zero (N 0) F:=Or.inl ⟨rfl,rfl⟩
 have hMove:moveI M A.zero A.zero (N 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hIM:inputMoveI M A.zero A.zero (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hs,hIn,hh,_,hw,_⟩:=verifyStep3410 A P raw q b 19 0 0 21 0 1 1 (by omega) (by omega)
   n T row A.zero A.zero A.zero A.zero W F hTrace hi (zero_le A C _) (zero_le A C _) hB.1 hB.2.1 hSym hB.2.2.1 hB.2.2.2 hTable hMove hIM
 exact ⟨hs,hIn,hh,hw⟩
#print axioms inputBackStep3626
#print axioms inputBackExit3626

def inputBackD3626:DFormula:=dand
 (bitD (.var 5) (stateT3346 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (nTerm3101 19)))
 (dand (bitD (.var 5) (inputT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 8)))
  (dand (bitD (.var 5) (candHeadT3402 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
   (zeroBitsD3586 (.var 5) (candCellT3402 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))))

theorem inputBackExact3626(q b n T row W x width head ip:A.α):
 feval E (clearPrefixEnv3610 A q b n T row W x width head ip) inputBackD3626↔
 InputBack3626 A P q b n T row W head:=by
 unfold inputBackD3626 InputBack3626
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,
   bitD_internal E H Q,candHeadTExact3402 A P,zeroBitsExact3586 A P,candCellTExact3402 A P]
 simp only [Arithmetic.teval,clearPrefixEnv3610,nTermEval3101 A P]
 rfl
def inputBackScanD3626:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF clearScanMap3610 inputBackD3626)))

theorem inputBackScanExact3626(k width q b n T start W x ip:A.α):
 feval E (Arithmetic.push k (clearScanEnv3610 A width q b n T start W x ip)) inputBackScanD3626↔
 (leP A k width→∃h,A.add k h=width∧InputBack3626 A P q b n T (A.add start k) W h):=by
 unfold inputBackScanD3626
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
 rw [he,inputBackExact3626 A P]
 rfl

include P in
theorem inputBackAt3626(raw:List Bool)(q b:Nat)(hq:21<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width (sc M n))(hn:leP A (sc M n) T)
 (hBase:InputBack3626 A P (N q) (N b) n T start W width)
 (hTable:∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 19 a 0 19 0 1 0)
 (k:A.α)(hk:leP A k width):
 ∃h,A.add k h=width∧InputBack3626 A P (N q) (N b) n T (A.add start k) W h:=by
 let ρ:=clearScanEnv3610 A width (N q) (N b) n T start W x ip
 have hb:feval E (Arithmetic.push A.zero ρ) inputBackScanD3626:=(inputBackScanExact3626 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by
   refine ⟨width,zero_add A C _,?_⟩;rwa [(C).add0])
 have hs:∀k,feval E (Arithmetic.push k ρ) inputBackScanD3626→feval E (Arithmetic.push (A.succ k) ρ) inputBackScanD3626:=by
   intro k hk
   apply (inputBackScanExact3626 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k width:=(succ_le_lt A C _ _).mp hK
   obtain ⟨h,he,hF⟩:=(inputBackScanExact3626 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   rcases zero_or_succ A C h with hz|⟨p,hp⟩
   · rw [hz,(C).add0] at he;exact False.elim (lt_irrefl A C _ (he ▸ hlt))
   subst h
   have hP:leP A (sc M p) (sc M n):=by
     rw [scEq3005 A P p]
     apply le_trans A C _ _ _ _ hSize
     rw [←he];exact add_ge_right A C _ _
   have hi:ltP A (A.add start k) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hNext:=inputBackStep3626 A P raw q b hq n T (A.add start k) W F p hTrace hi hP
      (by rw [scEq3005 A P];exact hF) hTable
   refine ⟨p,by rwa [succ_add A C,←(C).addS],?_⟩
   rw [(C).addS,←scEq3005 A P]
   exact hNext
 exact (inputBackScanExact3626 A P _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C inputBackScanD3626 ρ hb hs k) hk
#print axioms inputBackExact3626
#print axioms inputBackScanExact3626
#print axioms inputBackAt3626

include P in
theorem inputBackAll3626(raw:List Bool)(q b:Nat)(hq:21<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width (sc M n))(hn:leP A (sc M n) T)
 (hBase:InputBack3626 A P (N q) (N b) n T start W width)
 (hTable:∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 19 a 0 19 0 1 0)
 (hExit:StdVerifyRow3410 raw q b 19 0 0 21 0 1 1):
 let row:=sc M (A.add start width)
 (M).bit (stateAtI M (N q) (N b) n T row (N 21)) W∧
 (M).bit (inputAtI M (N q) (N b) n T row A.zero) W∧
 (M).bit (headAtI M (N q) (N b) n T row (N 2) A.zero) W∧
 pairAtI M W (cellAtI M (N q) (N b) n T row (N 2) A.zero) (N 0):=by
 obtain ⟨h,he,hF⟩:=inputBackAt3626 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hn hBase hTable width (le_refl A C _)
 have hz:h=A.zero:=add_cancel_left A C _ _ _ (he.trans ((C).add0 _).symm)
 subst h
 exact inputBackExit3626 A P raw q b hq n T (A.add start width) W F hTrace hEnd hF hExit
#print axioms inputBackAll3626
end ATG.PAResearch.L3626
