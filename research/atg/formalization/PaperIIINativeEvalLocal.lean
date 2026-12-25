import PaperIIINativePackedLocal
import PaperIIINativeEvalPacked

namespace ATGPaperIIINativePackedLocal
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF ATGPaperIIINativePhysicalLayout ATGPaperIIINativeRailBound
open ATGPaperIIINativePlan ATGPaperIIINativeFieldExact ATGPaperIIINativeIteration ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject
open ATGPaperIIINativeRailBound ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject


theorem native_packed_local_at (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (F : M.Str) (hEval : NativeEvalAt M C n T) :
    let q:=nv M C.q
    let b:=nv M (width C.q)
    ∃ W,M.length W=suc M (totalM M C.q n T) ∧ M.bit (totalM M C.q n T) W ∧ RankBits M W C.q ∧
      (∀ i,M.le i T→LocalShape M q n T i (RowRead M q b n T W i)) ∧
      (∀ f,Well M q n T f→(RowRead M q b n T W M.zero (addr M q n T f) ↔ nativeInitTruth M q n T (addr M q n T f))) ∧
      ∀ i,strict M i T→∃ S P,Selected M q n T i F (RowRead M q b n T W i) S ∧
        PlanFor M C n S P ∧ PlanBounds M C n i P ∧
        ∀ f,Well M q n T f→(RowRead M q b n T W (suc M i) (addr M q n T f) ↔
          FieldTruth M q n T S P (RowRead M q b n T W i) f) := by
  let s : SEnv M := fun _=>F
  let BF:=basic_facts M HV s
  obtain ⟨Y,W,hL,hMark,hRank,hRow,hShape,hInit,hStep⟩ := native_packed_rows_at M HV C E0 hp n T s hEval
  refine ⟨W,hL,hMark,hRank,?_,hInit,?_⟩
  · intro i hi
    exact shape_transfer M HV s _ _ _ _ _ _ (fun f hf=>(hRow i hi _ (field_inside BF HV s _ _ _ f hf)).symm) (hShape i hi)
  · intro i hi
    obtain ⟨S,P,hS,hP,hPb,hF⟩ := hStep i hi
    refine ⟨S,P,selected_transfer M HV s _ _ _ _ _ _ _ S (fun c hc=>(hRow i hi.1 c hc).symm) hS,hP,hPb,?_⟩
    intro f hf
    exact (hF f hf).trans (fieldTruth_transfer M _ _ _ S P _ _ f
      ((hRow i hi.1 _ (field_inside BF HV s _ _ _ f hf)).symm))

end ATGPaperIIINativePackedLocal
#print axioms ATGPaperIIINativePackedLocal.native_packed_local_at
