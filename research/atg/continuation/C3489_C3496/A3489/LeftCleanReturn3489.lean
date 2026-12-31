import CleanReturn3489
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
theorem leftCleanupReturn3489(start L:A.α)
 (hEnd:leP A (A.succ (cleanTime3489 A start L)) D.T)
 (hf:FindFrame3489 A P D start (A.succ A.zero))
 (hleft:D.V A.zero=num M 2)(hright:D.V (A.succ L)=num M 2)
 (hbin:∀p,ltP A A.zero p→ltP A p (A.succ L)→D.V p=A.zero∨D.V p=num M 1)
 (hblank:∀p,ltP A (A.succ L) p→D.V p=A.zero)
 (hr:leP A D.r D.mx)(hside:D.side.val=0)(hquery:D.h=A.succ D.mx):
 Returned3481 A P (cq3489 A P D) (cb3489 A P D) D.n D.T
  (A.succ (cleanTime3489 A start L)) D.mx D.K D.U D.r D.a D.B D.out D.W D.sg ∧
 (∀j,ltP A j D.out→((M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T start j) D.W↔
  (M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T (A.succ (cleanTime3489 A start L)) j) D.W)):=by
 have ht:ltP A (cleanTime3489 A start L) D.T:=(succ_le_lt A C _ _).mp hEnd
 obtain ⟨hc,hbits⟩:=fullCleanup3489 A P D start L (lt_le A _ _ ht) hf hleft hright hbin hblank
 rw [hquery,hside] at hc
 have hret:=originLeftPrefix3481 A P D.q0 D.b0 D.E0 D.R0 D.n D.T (cleanTime3489 A start L) D.e D.W D.F
  D.mx D.K D.U D.r D.a D.B D.out D.sg D.ctx D.hsg ht D.ho hr hc
 exact ⟨hret.1,fun j h=>(hbits j h).trans (hret.2 j h)⟩
#print axioms leftCleanupReturn3489
end ATG.PAResearch.A3489
