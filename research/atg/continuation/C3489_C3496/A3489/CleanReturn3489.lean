import FullClean3489
namespace ATG.PAResearch.A3489
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.A3481 ATG.PAResearch.ROOT3455
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3452 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
variable(D:CleanData3489 A P)
include P in
theorem nonleftCleanupReturn3489(start L J:A.α)
 (hEnd:leP A (originReturnTime3481 A (cleanTime3489 A start L) J) D.T)
 (hf:FindFrame3489 A P D start (A.succ A.zero))
 (hleft:D.V A.zero=num M 2)(hright:D.V (A.succ L)=num M 2)
 (hbin:∀p,ltP A A.zero p→ltP A p (A.succ L)→D.V p=A.zero∨D.V p=num M 1)
 (hblank:∀p,ltP A (A.succ L) p→D.V p=A.zero)
 (hr:leP A D.r D.mx)(hj:leP A J (A.add D.K D.a))(hside:D.side.val≠0)
 (hquery:D.h=A.succ (A.add (A.succ D.mx) J)):
 Returned3481 A P (cq3489 A P D) (cb3489 A P D) D.n D.T
  (originReturnTime3481 A (cleanTime3489 A start L) J) D.mx D.K D.U D.r D.a D.B D.out D.W D.sg ∧
 (∀j,ltP A j D.out→((M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T start j) D.W↔
  (M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T (originReturnTime3481 A (cleanTime3489 A start L) J) j) D.W)):=by
 have hp:leP A (cleanTime3489 A start L) D.T:=by
   unfold originReturnTime3481 qrewTime3481 at hEnd
   exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hEnd))
 obtain ⟨hc,hbits⟩:=fullCleanup3489 A P D start L hp hf hleft hright hbin hblank
 rw [hquery] at hc
 have hret:=originReturn3481 A P D.q0 D.b0 D.E0 D.R0 D.n D.T (cleanTime3489 A start L) D.e D.W D.F
  D.mx D.K D.U D.r D.a D.B D.out J D.side D.sg D.ctx hside D.hsg hEnd D.ho hr hj hc
 exact ⟨hret.1,fun j h=>(hbits j h).trans (hret.2 j h)⟩
#print axioms nonleftCleanupReturn3489
end ATG.PAResearch.A3489
