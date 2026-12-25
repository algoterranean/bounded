import PaperIIINativeRailBound
import PaperIIIDNFOneEvaluation

namespace ATGPaperIIINativeRailBound
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativeSelectorEdgeSound
open ATGPaperIIINativePlan ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllEdge ATGPaperIIINativeAllDNF
open ATGPaperIIINativeWidth ATGPaperIIINativeRawWidth ATGPaperIIINativeIteration ATGPaperIIINativePhysicalLayout
open ATG.GuardedResourcePrograms hiding pairM
open ATGPaperIIIMCVPDNFIteration
def NativeEvalAt (M : Model) (C : Code) (n T : M.Num) : Prop :=
  MCVPEvalAt M (fullWidth M (rawWidth M (nv M C.q) n T)) (evenM M (suc M T))


theorem native_physical_rows_at (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (s : SEnv M) (hEval : NativeEvalAt M C n T) :
    let q:=nv M C.q
    let B:=rawWidth M q n T
    let g:=fullWidth M B
    ∃ W : M.Str,
      (∀ x,M.le x B→∀ p,M.le p M.one→
        (RowBit M W M.zero (literalKey M x p) ↔ (p=M.zero ↔ nativeInitTruth M q n T x))) ∧
      ∀ z,M.le z T→∀ y,M.le y B→∀ p,M.le p M.one→
        ∀ Old : M.Num→Prop,LocalShape M q n T z Old→
        (∀ x,strict M x (rowSizeM M q n T)→∀ p,M.le p M.one→(RowBit M W z (literalKey M x p) ↔ (Old x ↔ p=M.zero)))→
        ∃ S P,Selected M q n T z (s 0) Old S ∧ PlanFor M C n S P ∧
          (RowBit M W (suc M z) (literalKey M y p) ↔
            ∃ extra,FieldPlan M q n T y p extra S P ∧ ExtraTruth M g extra (RowBit M W z)) := by
  let BF:=basic_facts M HV s
  let q:=nv M C.q
  let B:=rawWidth M q n T
  let g:=fullWidth M B
  let ns:=nativeEnv q n T
  have h3 : M.le (nv M 3) B := sumM_bound BF HV s _ _ (by simp [rawBounds])
  have hOne : M.le M.one B := by
    rw [← nv_one BF HV s]; exact le_trans BF HV s _ _ _ (nv_le BF 1 3 (by decide)) h3
  obtain ⟨W,hI,hD⟩ := actual_DNF_iteration_at M HV nativeSelectorAnd (nativeAllOr C) nativeInit ns s hEval
  refine ⟨W,?_,?_⟩
  · intro x hx p hp
    have hRail := rail_width BF HV s B x p hx (le_trans BF HV s _ _ _ hp hOne)
    rw [hI _ hRail,nativeInit_sem]
    constructor
    · rintro ⟨x',hx',p',hp',heq,h⟩
      obtain ⟨e1,e2⟩ := pairM_injective BF HV s _ _ _ _ heq
      subst x' p'; exact h
    · intro h
      exact ⟨x,hx,p,hp,rfl,h⟩
  · intro z hz y hy p hp' Old hShape hRails
    have hPair := rail_width BF HV s B y p hy (le_trans BF HV s _ _ _ hp' hOne)
    obtain ⟨S,P,hS,hP,H⟩ := native_all_bit_DNF_local M HV C E0 hp ns s z y p rfl
      (le_trans BF HV s _ _ _ hy (raw_width BF HV s B)) hp' Old (RowBit M W z) hShape hRails
      (full_native_width BF HV s q n T z y p (s 0) C hy hp')
    refine ⟨S,P,hS,hP,?_⟩
    exact (hD z hz _ hPair).trans H


end ATGPaperIIINativeRailBound
#print axioms ATGPaperIIINativeRailBound.native_physical_rows_at
