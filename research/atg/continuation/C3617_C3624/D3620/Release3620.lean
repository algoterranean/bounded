import BaseCleanup3604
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

include P in
theorem releaseTime3620(i m:A.α):
 baseCleanEnd3604 A P (sc M (sc M i)) m=A.add i (A.add (A.add m m) (num M 4)):=by
 unfold baseCleanEnd3604 baseCleanMid3604
 simp only [scEq3005 A P]
 rw [numSucc2973 A P 3,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
 change A.succ (A.add (A.succ (A.add (A.succ (A.succ i)) m)) m)=A.add i (A.add (A.add m m) (A.succ (A.succ (A.succ (A.succ A.zero)))))
 simp only [(C).addS,(C).add0,succ_add A C,add_assoc A C]
#print axioms releaseTime3620

structure ReleaseTables3620(q b e W h D:A.α)(parity:Bool):Prop where
 final : FinalTable3604 A P q b e W h parity true
 wipe : WipeExitTable3556 A P q b e W (roundState3564 A P h 1) (roundState3564 A P h 2) parity
 baseEcho : EchoTable3564 A P q b e h [0,1] 1
 otherEcho : ∀u:Nat,u<5→u≠(if parity then 2 else 0)→EchoTable3564 A P q b e h [0,1] u
 forward : BaseTable3604 A P q b e W (roundState3564 A P h 2) (roundState3564 A P h 2) (M).one A.zero (num M 2)
 exit : BaseTable3604 A P q b e W (roundState3564 A P h 2) (roundState3564 A P h 3) (num M 2) A.zero A.zero
 back : BaseTable3604 A P q b e W (roundState3564 A P h 3) (roundState3564 A P h 3) A.zero A.zero A.zero
 release : BaseTable3604 A P q b e W (roundState3564 A P h 3) D (num M 2) A.zero (M).one
 forwardEcho : ∀u:Nat,u<5→u≠1→EchoTable3564 A P q b e h [2] u
 backEcho : ∀u:Nat,u<5→u≠1→EchoTable3564 A P q b e h [3] u

def ReleaseFrame3620(q b n T original row W D ip h4:A.α):Prop:=
 (M).bit (stateAtI M q b n T row D) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (∀u:Nat,u<4→(M).bit (headAtI M q b n T row (num M u) A.zero) W ∧
  ∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T row (num M u) p))∧
 (M).bit (headAtI M q b n T row (num M 4) h4) W∧
 RowCells3572 A P q b n T original row W (num M 4)

include P in
theorem actualRelease3620(q b n T original i e W F h m D ip h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (tab:ReleaseTables3620 A P q b e W h D parity)
 (hq0:ltP A (roundState3564 A P h 0) q)(hq1:ltP A (roundState3564 A P h 1) q)
 (hq2:ltP A (roundState3564 A P h 2) q)(hq3:ltP A (roundState3564 A P h 3) q)
 (hTime:leP A (baseCleanEnd3604 A P (sc M (sc M i)) m) T)
 (hM:leP A (A.succ m) T)(hip:leP A ip (sc M n))(hh4:leP A h4 T)
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T original (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q b n T original (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q b n T original (num M 1) (A.succ m)))
 (hTail:∀p,ltP A (A.succ m) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T original (num M 1) p))
 (hScratch:∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T original (num M 3) p))
 (hFrame:RoundFrame3596 A P q b n T original i W (roundState3564 A P h 0) A.zero ip A.zero h4 parity):
 ReleaseFrame3620 A P q b n T original (baseCleanEnd3604 A P (sc M (sc M i)) m) W D ip h4:=by
 let start:=sc M (sc M i)
 let z:=baseCleanEnd3604 A P start m
 have hstart:leP A start T:=by
   have h1:leP A (A.add start m) (baseCleanMid3604 A P start m):=by
     unfold baseCleanMid3604
     rw [scEq3005 A P]
     exact lt_le A _ _ (lt_self_succ A C _)
   have h2:leP A (A.add (baseCleanMid3604 A P start m) m) z:=by
     unfold z baseCleanEnd3604
     rw [scEq3005 A P]
     exact lt_le A _ _ (lt_self_succ A C _)
   exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ h1 (le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ h2 hTime)))
 have hi:ltP A (sc M i) T:=lt_le_trans A C _ _ _ (by change ltP A (sc M i) (sc M (sc M i));rw [scEq3005 A P (sc M i)];exact lt_self_succ A C _) hstart
 have hi':ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
 have hOne:leP A (sc M A.zero) T:=by rw [scEq3005 A P A.zero];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr (zero_le A C m))) hM
 obtain ⟨hs1,_,_,_⟩:=finalZeroActive3604 A P q b n T original i e W F h ip A.zero h4 parity hTrace tab.final hq0 hi' hOne hFrame
 obtain ⟨hs2,haHead,haZero⟩:=finalZeroClear3604 A P q b n T original i e W F h ip A.zero h4 parity hTrace tab.final tab.wipe hq0 hq1 hi hOne hFrame
 obtain ⟨hs,hI,_,_,hdHead,hdZero,hbHead,h3Head,h4Head,hbCells,h3Cells,h4Cells⟩:=hFrame
 obtain ⟨hb',hI',hbC⟩:=twoTailEcho3604 A P q b n T e W F i h (sc M A.zero) ip 1 (by decide) hTrace tab.baseEcho hq0 hq1 hi hOne hip hs hs1 hbHead hI
 have hbTotal:=rowCellsTrans3572 A P q b n T original i start W (num M 1) hbCells hbC
 have hReady:=baseEraseReady3604 A P m q b n T start W (roundState3564 A P h 2) hs2 hb'
    (fun p hp=>rowOne3588 A P q b n T original start W (num M 1) (A.succ p)
      (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr (lt_le A _ _ hp))) hM) hbTotal (hBase p hp))
    (rowTwo3588 A P q b n T original start W (num M 1) A.zero (zero_le A C _) hbTotal hLeft)
    (rowTwo3588 A P q b n T original start W (num M 1) (A.succ m) hM hbTotal hRight)
    (fun p hp ht=>rowZero3588 A P q b n T original start W (num M 1) p ht hbTotal (hTail p hp ht))
 obtain ⟨hsZ,hbZ,hbZeros,hRows,hRows2⟩:=actualBaseCleanup3604 A P m q b n T start e W F h D hTrace tab.forward tab.exit tab.back tab.release hq2 hq3 hTime hM hReady
 have hEcho(u:Nat)(hu:u<5)(hne:u≠1)(old:A.α)(ho:leP A old T)
    (hh:(M).bit (headAtI M q b n T start (num M u) old) W):
    (M).bit (headAtI M q b n T z (num M u) old) W∧
    (M).bit (inputAtI M q b n T z ip) W∧RowCells3572 A P q b n T start z W (num M u):=
   baseCleanEcho3604 A P m q b n T start e W F h old ip u hu hTrace (tab.forwardEcho u hu hne) (tab.backEcho u hu hne) hq2 hq3 hTime ho hip hh hI' hRows hRows2
 have hBoth(u:Nat)(hu:u<5)(hne:u≠1)(hnSrc:u≠(if parity then 2 else 0))(old:A.α)(ho:leP A old T)
    (hh:(M).bit (headAtI M q b n T i (num M u) old) W):
    (M).bit (headAtI M q b n T z (num M u) old) W∧
    (M).bit (inputAtI M q b n T z ip) W∧RowCells3572 A P q b n T i z W (num M u):=by
   obtain ⟨hh',_,hc⟩:=twoTailEcho3604 A P q b n T e W F i h old ip u hu hTrace (tab.otherEcho u hu hnSrc) hq0 hq1 hi ho hip hs hs1 hh hI
   obtain ⟨hh'',hI'',hc'⟩:=hEcho u hu hne old ho hh'
   exact ⟨hh'',hI'',rowCellsTrans3572 A P q b n T i start z W (num M u) hc hc'⟩
 have hSrc(u:Nat)(he:u=(if parity then 2 else 0)):
    (M).bit (headAtI M q b n T z (num M u) A.zero) W∧∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T z (num M u) p):=by
   have hu:u<5:=by cases parity <;> simp_all
   have hne:u≠1:=by cases parity <;> simp_all
   have hl:num M u=srcLane3540 A P parity:=by rw [he];rfl
   obtain ⟨hh,_,hc⟩:=hEcho u hu hne A.zero (zero_le A C _) (hl.symm ▸ haHead)
   exact ⟨hh,fun p hp=>rowZero3588 A P q b n T start z W (num M u) p hp hc (hl.symm ▸ haZero p hp)⟩
 have hDst(u:Nat)(he:u=(if parity then 0 else 2)):
    (M).bit (headAtI M q b n T z (num M u) A.zero) W∧∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T z (num M u) p):=by
   have hu:u<5:=by cases parity <;> simp_all
   have hne:u≠1:=by cases parity <;> simp_all
   have hn:u≠(if parity then 2 else 0):=by cases parity <;> simp_all
   have hl:num M u=dstLane3556 A P parity:=by cases parity <;> simp_all [dstLane3556,srcLane3540]
   obtain ⟨hh,_,hc⟩:=hBoth u hu hne hn A.zero (zero_le A C _) (hl.symm ▸ hdHead)
   exact ⟨hh,fun p hp=>rowZero3588 A P q b n T i z W (num M u) p hp hc (hl.symm ▸ hdZero p hp)⟩
 obtain ⟨h3Z,hIZ,h3C⟩:=hBoth 3 (by decide) (by decide) (by cases parity <;> decide) A.zero (zero_le A C _) h3Head
 obtain ⟨h4Z,_,h4C⟩:=hBoth 4 (by decide) (by decide) (by cases parity <;> decide) h4 hh4 h4Head
 have h3All:=rowCellsTrans3572 A P q b n T original i z W (num M 3) h3Cells h3C
 refine ⟨hsZ,hIZ,?_,h4Z,rowCellsTrans3572 A P q b n T original i z W (num M 4) h4Cells h4C⟩
 intro u hu
 have hCases:u=0∨u=1∨u=2∨u=3:=by omega
 rcases hCases with rfl|rfl|rfl|rfl
 · cases parity
   · exact hSrc 0 rfl
   · exact hDst 0 rfl
 · exact ⟨hbZ,hbZeros⟩
 · cases parity
   · exact hDst 2 rfl
   · exact hSrc 2 rfl
 · exact ⟨h3Z,fun p hp=>rowZero3588 A P q b n T original z W (num M 3) p hp h3All (hScratch p hp)⟩
#print axioms actualRelease3620
end ATG.PAResearch.D3604
