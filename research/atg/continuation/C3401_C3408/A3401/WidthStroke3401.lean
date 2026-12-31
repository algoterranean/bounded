import WidthPrefix3401
namespace ATG.PAResearch.A3401
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual token 100 (stroke): state6 has read high pair10, then input
-- symbol1 (bit0); write trit1 on work tape1, increment its head.
theorem strokeTable(w v:Nat)(hw:w<3)(hv:v<3):
    staticTag (scanN 6 1 w v)=1∧
    staticAction (scanN 6 1 w v) 0=w∧staticAction (scanN 6 1 w v) 1=1∧
    staticAction (scanN 6 1 w v) 2=2∧staticAction (scanN 6 1 w v) 3=1∧
    staticAction (scanN 6 1 w v) 4=2∧staticAction (scanN 6 1 w v) 5=0:=by
  have ht:=widthTableExact ⟨6,by decide⟩ ⟨1,by decide⟩ ⟨w,hw⟩ ⟨v,hv⟩ (by decide)
  exact ⟨ht.1,ht.2 0,ht.2 1,ht.2 2,ht.2 3,ht.2 4,ht.2 5⟩

noncomputable def strokeH(H:A.α→A.α)(j:A.α):A.α:=if j=A.zero then H j else sc M (H j)
noncomputable def strokeV(H:A.α→A.α)(V:A.α→A.α→A.α)(j p:A.α):A.α:=
  if j≠A.zero ∧ p=H j then num M 1 else V j p

include P in
theorem widthStrokeStep(ρ:A.Env)(q b n T i e W F ip k:A.α)
    (w v:Nat)(H:A.α→A.α)(V:A.α→A.α→A.α)
    (hQ:ρ 0=q)(hb:ρ 1=b)(hWidth:b=(M).length (A.succ q))(hq:leP A (num M 67) q)
    (hBits:RowBits A P wrappedRowsD ρ q b e)(hR:RankLocal3229 A P q b W)
    (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hw:w<3)(hv:v<3)
    (hFrame:SFrame A P q b n T i (num M 6) ip W H V)(hIp:ltP A ip (sc M n))
    (hInput:inputSymbolI M n ip (num M 1) F)
    (hW:V (num M 0) (H (num M 0))=num M w)(hV:V (num M 1) (H (num M 1))=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M q b n T i k) W):
    SFrame A P q b n T (sc M i) (num M 1) (sc M ip) W (strokeH A P H) (strokeV A P H V)∧
      (M).bit (sOutLen M q b n T (sc M i) k) W:=by
  obtain ⟨hd,h0,h1,h2,h3,h4,h5⟩:=strokeTable w v hw hv
  have hm:inputMoveI M ip (sc M ip) (num M (staticAction (scanN 6 1 w v) 2)) (sc M n):=by
    rw [h2]
    exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hIp,rfl⟩⟩)
  have hHead:∀j,ltP A j (num M 2)→moveI M (H j) (strokeH A P H j) (rowMv A P (scanN 6 1 w v) j):=by
    intro j hj
    unfold rowMv strokeH
    rw [h3,h4]
    by_cases he:j=A.zero
    · rw [if_pos he,if_pos he];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
    · rw [if_neg he,if_neg he];exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=H j→strokeV A P H V j p=rowWr A P (scanN 6 1 w v) j)∧(p≠H j→strokeV A P H V j p=V j p):=by
    intro j p hj hp
    unfold strokeV rowWr
    rw [h0,h1]
    refine ⟨fun he=>?_,fun he=>by simp [he]⟩
    subst p
    by_cases hz:j=A.zero
    · subst j;simpa using hW
    · simp [hz]
  have hh:=staticSilentStep A P ρ q b n T i e W F ip (sc M ip) k 6 1 w v H (strokeH A P H) V (strokeV A P H V)
    hQ hb hWidth hq hBits hR hBody ht (by decide) (by decide) hw hv hFrame (lt_le A _ _ hIp)
    hInput hW hV hm hHead hNew h5 hk hOut
  unfold staticDestV at hh
  rw [hd,if_pos (by decide : 1<68)] at hh
  exact hh

#print axioms strokeTable
#print axioms widthStrokeStep
end ATG.PAResearch.A3401
