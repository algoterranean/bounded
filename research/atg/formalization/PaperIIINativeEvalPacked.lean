import PaperIIINativePackedProject
import PaperIIINativeEvalInvariant

namespace ATGPaperIIINativePackedProject
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanStep
open ATGPaperIIIGenericScanHost ATGPaperIIINativeScanFormula ATGPaperIIINativeSelector
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativeInvariant
open ATGPaperIIINativePhysicalLayout
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIGenericScanRows
open ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativePhysicalLayout
open ATGPaperIIINativeInvariant ATGPaperIIINativeIteration ATGPaperIIINativePlan ATGPaperIIINativeFieldExact
open ATGPaperIIINativeRailBound ATGPaperIIINativeInvariant


theorem native_packed_rows_at (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (s : SEnv M) (hEval : NativeEvalAt M C n T) :
    let q:=nv M C.q
    let b:=nv M (width C.q)
    ∃ Y W,M.length W=suc M (totalM M C.q n T) ∧
      M.bit (totalM M C.q n T) W ∧ RankBits M W C.q ∧
      (∀ i,M.le i T→∀ c,strict M c (rowSizeM M q n T)→
        (RowRead M q b n T W i c ↔ PosRow M Y i c)) ∧
      (∀ i,M.le i T→LocalShape M q n T i (PosRow M Y i)) ∧
      (∀ f,Well M q n T f→(RowRead M q b n T W M.zero (addr M q n T f) ↔
        nativeInitTruth M q n T (addr M q n T f))) ∧
      ∀ i,strict M i T→∃ S P,Selected M q n T i (s 0) (PosRow M Y i) S ∧
        PlanFor M C n S P ∧ PlanBounds M C n i P ∧
        ∀ f,Well M q n T f→(RowRead M q b n T W (suc M i) (addr M q n T f) ↔
          FieldTruth M q n T S P (PosRow M Y i) f) := by
  let BF:=basic_facts M HV s
  obtain ⟨Y,hGood,hInit,hStep⟩ := native_good_rows_at M HV C E0 hp n T s hEval
  obtain ⟨W,hL,hMark,hRank,hRow⟩ := packed_project M HV C.q n T Y
  refine ⟨Y,W,hL,hMark,hRank,hRow,fun i hi=>(hGood i hi).1,?_,?_⟩
  · intro f hf
    exact (hRow _ (BF.B9 _) _ (field_inside BF HV s _ _ _ f hf)).trans (hInit f hf)
  · intro i hi
    obtain ⟨S,P,hS,hP,hB,hF⟩ := hStep i hi
    refine ⟨S,P,hS,hP,hB,?_⟩
    intro f hf
    exact (hRow _ (suc_le_of_strict BF _ _ hi) _ (field_inside BF HV s _ _ _ f hf)).trans (hF f hf)

end ATGPaperIIINativePackedProject
#print axioms ATGPaperIIINativePackedProject.native_packed_rows_at
