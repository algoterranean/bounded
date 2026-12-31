import FrameAdvance3387
import StaticData3369
import WrapDispatch3369
namespace ATG.PAResearch.Z3395
open ATG.PAResearch.Z3387
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.A3369
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The actual finite wrapper row indexed 0, as generated in StaticData3369.
theorem initRowLiteral:staticTag 0=1 ∧
    staticAction 0 0=0 ∧ staticAction 0 1=2 ∧ staticAction 0 2=2 ∧
    staticAction 0 3=1 ∧ staticAction 0 4=2 ∧ staticAction 0 5=0:=by decide

noncomputable def initH(j:A.α):A.α := if j=A.zero then A.zero else (M).one
noncomputable def initWr(j:A.α):A.α := if j=A.zero then A.zero else num M 2
noncomputable def initMv(j:A.α):A.α := if j=A.zero then (M).one else num M 2
noncomputable def initV(j p:A.α):A.α := if j≠A.zero∧p=A.zero then num M 2 else A.zero

-- Actual literal row-0 bit certificate, with rank of destination 1
-- in the very same history. No state-reachability premise.
def InitRowCert(q b e W:A.α):Prop:=
  leP A (M).one (A.succ q)∧
  (∀j,ltP A j b→((M).bit (A.add (sCodeRow M q b A.zero) j) e↔
    rankBit3229 A P W b (M).one j))∧
  pairAtI M e (sAction M q b A.zero (num M 2)) (num M 2)∧
  pairAtI M e (sAction M q b A.zero (num M 5)) A.zero∧
  (∀j,ltP A j (num M 2)→pairAtI M e (sAction M q b A.zero j) (initWr A P j))∧
  (∀j,ltP A j (num M 2)→pairAtI M e (sAction M q b A.zero ((M).add (sc M (num M 2)) j)) (initMv A P j))

include P in
theorem initMotion(j:A.α):moveI M A.zero (initH A P j) (initMv A P j):=by
  unfold initH initMv
  by_cases h:j=A.zero
  · rw [if_pos h,if_pos h]
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · rw [if_neg h,if_neg h]
    exact Or.inr (Or.inr ⟨rfl,by exact (zero_add A C _).symm⟩)

include P in
theorem initCellUpdate(j p:A.α):
    (p=A.zero→initV A P j p=initWr A P j)∧(p≠A.zero→initV A P j p=A.zero):=by
  unfold initV initWr
  by_cases h:j=A.zero <;> by_cases hp:p=A.zero <;> simp [h,hp]

include P in
theorem zeroSScan:sScanRow M A.zero A.zero A.zero A.zero=A.zero:=by
  change A.add (A.mul A.zero (num M 36))
    (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) A.zero) A.zero)) A.zero)=A.zero
  simp [zero_mul A C,(C).mul0,(C).add0,zero_add A C]

/- Genuine full search body, actual blank initialization, finite row-0
certificate: reach actual width scanner state 1 with origin marker on
tape1, head1 and input head advanced, scratch blank, output silent. -/
include P in
theorem wrapperWidthEntry(q b n T e W F:A.α)
    (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (hR:RankLocal3229 A P q b W)(hq:ltP A A.zero q)(ht:ltP A A.zero T)
    (hCert:InitRowCert A P q b e W):
    SFrame A P q b n T (sc M A.zero) (M).one (M).one W (initH A P) (initV A P)∧
      (M).bit (sOutLen M q b n T (sc M A.zero) A.zero) W:=by
  obtain ⟨_,_,_,_,hInit,hShapes,hSteps⟩:=(searchBody_exact A P q b n T e W F).mp hBody
  have hShape:=hShapes A.zero (zero_le A C _)
  have hStep:=hSteps A.zero ht
  have hFrame:=blankSFrame A P q b n T e W F hInit
  have hInp:inputSymbolI M n A.zero A.zero F:=Or.inl ⟨rfl,rfl⟩
  obtain ⟨hnext,hni,hwork,hout⟩:=searchSelected A P q b n T A.zero A.zero A.zero A.zero A.zero A.zero e W F
    (fun _=>A.zero) (fun _ _=>A.zero) hq hShape hStep hFrame (zero_le A C _) hInp rfl rfl
  rw [zeroSScan A P] at hnext hni hwork hout
  have hState:=sDestination A P q b n T A.zero A.zero e W (M).one hR hCert.1 hnext hCert.2.1
  have hIMove:inputMoveI M A.zero (M).one (num M 2) (sc M n):=by
    apply Or.inr;apply Or.inr
    refine ⟨rfl,Or.inr ⟨?_,?_⟩⟩
    · apply (strictPA3085 A P _ _).mpr
      rw [scEq3005 A P];exact succ_pos A C n
    · exact (zero_add A C _).symm
  have hAdv:=searchFrameAdvance A P q b n T A.zero A.zero e W A.zero (M).one A.zero (M).one (num M 2)
    (fun _=>A.zero) (initH A P) (initWr A P) (initMv A P)
    (fun _ _=>A.zero) (initV A P) hFrame hShape hState hni hCert.2.2.1 hIMove hwork
    hCert.2.2.2.2.1 hCert.2.2.2.2.2
    (fun j _=>initMotion A P j) (fun j p _ _=>initCellUpdate A P j p)
  have hOut0:=searchInitial_output_zero M q b n T e W F hInit
  obtain ⟨hact,_⟩:=outputAction_advance A P q b n T A.zero A.zero e W A.zero A.zero hShape.2.2.2 hout
    (zero_le A C _) hOut0 hCert.2.2.2.1
  exact ⟨hAdv, hact.elim And.right (fun h=>False.elim (h.1 rfl))⟩

#print axioms initRowLiteral
#print axioms initMotion
#print axioms initCellUpdate
#print axioms zeroSScan
#print axioms wrapperWidthEntry
end ATG.PAResearch.Z3395
