import RightMicro3468
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def patchScratch3468(V:A.α→A.α→A.α)(p val j x:A.α):A.α:=
  if j=A.zero∧x=p then val else V j x

-- Real right delimiter transition: overwrite only actual old sentinel
-- and move scratch head right; old query and payload preserved. Exact
-- phase3 slot0 corresponds to old source state and side.
include P in
theorem rightMarkerAdvance3468(q b E R n T i e W F ip p h k s:A.α)(side:Fin 3)(a v:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)(hs:ltP A s q)
    (ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (coreOrdinal3468 A P q s side.val 2 0) ip W (cursorHeads3468 A p h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) p=num M 2)(hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (coreOrdinal3468 A P q s side.val 3 0) ip W
      (cursorHeads3468 A (A.succ p) h) (patchScratch3468 A V p A.zero)∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  let c:=phaseOut3460 A P q s side.val 3 0 0 v 2
  have hc:=rightCore3460 A P (wrapParams A P q b E R) s side 2 v hs (by decide) hv hg
  have hn:num M 1≠A.zero:=by intro he;have h':1=0:=numInj2981 A P he;omega
  have hSc0:V (num M 0) (cursorHeads3468 A p h (num M 0))=num M 2:=by
    simpa [cursorHeads3468,show num M 0=A.zero by rfl] using hW
  have hSc1:V (num M 1) (cursorHeads3468 A p h (num M 1))=num M v:=by
    simpa [cursorHeads3468,hn] using hV
  have hm:∀j,ltP A j (num M 2)→moveI M (cursorHeads3468 A p h j) (cursorHeads3468 A (A.succ p) h j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynMv,if_true,c,phaseOut3460]
      exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)
    · simp only [cursorHeads3468,dynMv,hn,if_false,c,phaseOut3460]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j x,ltP A j (num M 2)→leP A x T→
    (x=cursorHeads3468 A p h j→patchScratch3468 A V p A.zero j x=dynWr A c j)∧
    (x≠cursorHeads3468 A p h j→patchScratch3468 A V p A.zero j x=V j x):=by
    intro j x hj hx
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynWr,patchScratch3468,c,phaseOut3460,if_true,true_and]
      exact ⟨fun he=>if_pos he,fun he=>if_neg he⟩
    · simp only [cursorHeads3468,dynWr,patchScratch3468,hn,if_false,false_and,c,phaseOut3460]
      refine ⟨?_,fun _=>trivial⟩;intro he;rw [he];exact hV
  exact silentCoreStep3452 A P q b E R n T i e W F ip k (phaseOrdinal3444 A P q s side.val 2 0)
    (num M a) (num M 2) (num M v) c (cursorHeads3468 A p h) (cursorHeads3468 A (A.succ p) h)
    V (patchScratch3468 A V p A.zero) ctx ht
    (phaseLive3468 A P q s side 2 0 ⟨by decide,hs⟩) (phaseLive3468 A P q s side 3 0 ⟨by decide,hs⟩)
    (numeralLt A P a 4 ha) (numeralLt A P 2 3 (by decide)) (numeralLt A P v 3 hv)
    hc rfl rfl hFrame hIp hInput hSc0 hSc1 hm hNew hk hOut
#print axioms rightMarkerAdvance3468
end ATG.PAResearch.D3468
