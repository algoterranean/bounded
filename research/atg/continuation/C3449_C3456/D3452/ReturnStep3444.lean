import Cleanup3444
import RouteOutput3444
import TargetBound3385
namespace ATG.PAResearch.D3444
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.D3436
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem rewOrdinalBound3444(q:A.α)(sg:Nat)(hs:sg<2):ltP A (rewindOrdinal3436 A P q sg) (coreCnt A P q):=by
  apply shapeAddressBound A P q _ (.qrew ⟨sg,hs⟩)
  refine ⟨trivial,?_⟩
  change affineI3356 A P (1018433,70+sg) q=A.add (affineI3356 A P (1018433,70) q) (num M sg)
  exact affineConst3380 A P q (1018433,70) sg

-- Actual terminal-query rewind row has reached trit2. The concrete
-- literal ordinal and row are known; no hypothetical action or route.
-- Both work heads and every old cell unchanged (scratch already cleared).
-- Actual core source YES outputs false, source NO returns to flip state.
include P in
theorem actualRewindReturn3444(q0 b0 E0 R0 n T i e W F ip k:A.α)(sg a w:Nat)
    (H:A.α→A.α)(V:A.α→A.α→A.α)
    (hsrc:Eval M (fun j=>if j=0 then q0 else b0) (fun j=>if j=0 then E0 else R0) (staticFormula .decision))
    (hBits:RowBits A P wrappedRowsD (wrapParams A P q0 b0 E0 R0) (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) e)
    (hR:RankLocal3229 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) W)
    (hBody:Eval M (stepEnvI M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hsg:sg<2)(ha:a<4)(hw:w<3)
    (hFrame:SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
      (A.add (num M 67) (rewindOrdinal3436 A P q0 sg)) ip W H V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) (H (num M 0))=num M w)(hV:V (num M 1) (H (num M 1))=num M 2)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i k) W):
    let q:=wrapQ A P q0
    let b:=(M).length (A.succ q)
    SFrame A P q b n T (sc M i) (num M (if sg=0 then 13 else 24)) ip W H V ∧
    (if sg=0 then leP A (sc M k) T∧(M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
        ¬(M).bit (sOutBit M q b n T (sc M i) k) W
     else (M).bit (sOutLen M q b n T (sc M i) k) W) ∧
    (∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W)):=by
  dsimp
  let q:=wrapQ A P q0
  let b:=(M).length (A.succ q)
  let x:=rewindOrdinal3436 A P q0 sg
  let c:=returnCore3436 A P q0 sg w
  let o:=returnWrapped3436 A P sg w
  have hc:=rewindReturnRow3436 A P (wrapParams A P q0 b0 E0 R0) sg w hsg hw
  obtain ⟨hco,hr⟩:=returnRoute3436 A P q0 sg w hsg
  have hi:inputMoveI M ip ip o.im (sc M n):=Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hm:∀j,ltP A j (num M 2)→moveI M (H j) (H j) (dynMv A o j):=by
    intro j hj
    have he:dynMv A o j=num M 1:=by unfold dynMv;split <;> rfl
    rw [he];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V j p=dynWr A o j)∧(p≠H j→V j p=V j p):=by
    intro j p hj hp
    refine ⟨?_,fun _=>rfl⟩
    intro he;subst p
    rcases finiteTape A P j hj with rfl|rfl
    · simpa [dynWr,o,returnWrapped3436] using hW
    · have hn:num M 1≠A.zero:=by intro h;have h':1=0:=numInj2981 A P h;omega
      simpa [dynWr,hn,o,returnWrapped3436] using hV
  have hStep:=actualCoreStep3436 A P q0 b0 E0 R0 n T i e W F ip ip k x (num M a) (num M w) (num M 2)
    o c H H V V hsrc hBits hR hBody ht (rewOrdinalBound3444 A P q0 sg hsg)
    (numeralLt A P a 4 ha) (numeralLt A P w 3 hw) (numeralLt A P 2 3 (by decide))
    hc hco hr hFrame hIp hInput hW hV hi hm hNew hk hOut
  refine ⟨hStep.1,?_,hStep.2.2⟩
  dsimp [o,returnWrapped3436] at hStep
  by_cases hs:sg=0
  · rw [if_pos hs]
    have ho: o.out=num M 1:=by simp [o,returnWrapped3436,hs]
    rcases hStep.2.1 with ⟨hz,_⟩|⟨_,hb,hl,hv⟩
    · rw [if_pos hs] at hz;have he:1=0:=numInj2981 A P hz;omega
    · refine ⟨hb,hl,?_⟩
      intro hbit
      have he:=hv.mp hbit
      rw [if_pos hs] at he
      have h':1=2:=numInj2981 A P he;omega
  · rw [if_neg hs]
    rcases hStep.2.1 with ⟨_,hh⟩|⟨hn,_⟩
    · exact hh
    · rw [if_neg hs] at hn;exact False.elim (hn rfl)

#print axioms rewOrdinalBound3444
#print axioms actualRewindReturn3444
end ATG.PAResearch.D3444
