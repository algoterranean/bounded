import InitRows3444
import CoreStep3436
import TargetBound3385
namespace ATG.PAResearch.D3452
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

structure CoreCtx3452(q0 b0 E0 R0 n T e W F:A.α):Prop where
  source:Eval M (fun j=>if j=0 then q0 else b0) (fun j=>if j=0 then E0 else R0) (staticFormula .decision)
  bits:RowBits A P wrappedRowsD (wrapParams A P q0 b0 E0 R0) (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) e
  rank:RankLocal3229 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) W
  body:Eval M (stepEnvI M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search)
noncomputable def liveWrap3452(c:RowVals A):RowVals A:=
  ⟨A.add (num M 67) c.d,c.w0,c.w1,c.im,c.m0,c.m1,A.zero⟩

-- Real silent dynamic core row (the destination remains a live core
-- ordinal). The actual selected literal row carries the finite-control
-- and work actions; no hypothetical transition. Old output preserved.
include P in
theorem silentCoreStep3452(q0 b0 E0 R0 n T i e W F ip k x a w v:A.α)
    (c:RowVals A)(H H':A.α→A.α)(V V':A.α→A.α→A.α)
    (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(ht:ltP A i T)
    (hx:ltP A x (coreCnt A P q0))(hd:ltP A c.d (coreCnt A P q0))
    (ha:ltP A a (num M 4))(hw:ltP A w (num M 3))(hv:ltP A v (num M 3))
    (hc:CoreRel A P (wrapParams A P q0 b0 E0 R0) x w v c)
    (hSilent:c.out=A.zero)(hInputMove:c.im=num M 1)
    (hFrame:SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
      (A.add (num M 67) x) ip W H V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip a F)
    (hW:V (num M 0) (H (num M 0))=w)(hV:V (num M 1) (H (num M 1))=v)
    (hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A c j))
    (hNew:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V' j p=dynWr A c j)∧(p≠H j→V' j p=V j p))
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i k) W):
    let q:=wrapQ A P q0
    let b:=(M).length (A.succ q)
    SFrame A P q b n T (sc M i) (A.add (num M 67) c.d) ip W H' V' ∧
    (M).bit (sOutLen M q b n T (sc M i) k) W ∧
    ∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
  let o:=liveWrap3452 A P c
  have hco:fromWrapped A o c.d=c:=by cases c; simp_all [o,liveWrap3452,fromWrapped]
  have hr:Route A P (coreCnt A P q0) c.d o.d o.out:=Or.inl ⟨hd,rfl,rfl⟩
  have hi:inputMoveI M ip ip o.im (sc M n):=Or.inr (Or.inl ⟨hInputMove.trans (zero_add A C _),rfl⟩)
  have hm:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A o j):=by
    intro j hj;exact hHead j hj
  have hn:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V' j p=dynWr A o j)∧(p≠H j→V' j p=V j p):=by
    intro j p hj hp;exact hNew j p hj hp
  have hs:=actualCoreStep3436 A P q0 b0 E0 R0 n T i e W F ip ip k x a w v o c H H' V V'
    ctx.source ctx.bits ctx.rank ctx.body ht hx ha hw hv hc hco hr hFrame hIp hInput hW hV hi hm hn hk hOut
  exact ⟨hs.1,hs.2.1.elim And.right (fun he=>False.elim (he.1 rfl)),hs.2.2⟩

#print axioms silentCoreStep3452
end ATG.PAResearch.D3452
