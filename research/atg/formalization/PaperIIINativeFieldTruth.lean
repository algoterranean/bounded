import PaperIIINativeFieldExact

namespace ATGPaperIIINativeFieldTruth
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan
open ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllDNF ATGPaperIIINativeWidth ATGPaperIIINativeRawWidth
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover ATGPaperIIINativeFieldExact

theorem addr_raw_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T : M.Num) (f : Field M) (hf : Well M q n T f) :
    M.le (addr M q n T f) (rawWidth M q n T) := by
  let BF:=basic_facts M HV s
  have hSum (v : M.Num) (hv : v∈rawBounds M q n T) : M.le v (rawWidth M q n T) :=
    ATGPaperIIINativeRawWidth.sumM_bound BF HV s v _ hv
  cases f with
  | state c=>exact le_trans BF HV s _ _ _ hf (hSum _ (by simp [rawBounds]))
  | input j=>exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hf) (hSum _ (by simp [rawBounds,inCol]))
  | head t j=>
    exact le_trans BF HV s _ _ _ (head_col_mono BF HV s q n T t j hf.1 hf.2)
      (hSum _ (by simp [rawBounds]))
  | cell t j b=>
    have h := add_mono2 BF HV s _ _ _ _ (cell_col_mono BF HV s q n T t j hf.1 hf.2.1) hf.2.2
    exact le_trans BF HV s _ _ _ h (hSum (suc M (cellCol M q n T M.one T)) (by simp [rawBounds]))
  | outLen j=>exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hf) (hSum _ (by simp [rawBounds,outLenCol]))
  | outBit j=>
    exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hf))
      (hSum _ (by simp [rawBounds,outBitCol]))

theorem const_truth (M : Model) (g p : M.Num) (Q : Prop) (Y : M.Num→Prop) :
    (∃ extra,Const M extra p Q ∧ ExtraTruth M g extra Y) ↔ (p=M.zero ↔ Q) := by
  constructor
  · rintro ⟨e,⟨_,h⟩,_⟩; exact h
  · intro h; exact ⟨M.zero,⟨rfl,h⟩,Or.inl rfl⟩

theorem copy_truth (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (g x p : M.Num) (Y : M.Num→Prop) (hx : strict M (literalKey M x p) g) :
    (∃ extra,Copy M extra x p ∧ ExtraTruth M g extra Y) ↔ Y (literalKey M x p) := by
  let BF:=basic_facts M HV s
  constructor
  · rintro ⟨e,rfl,h⟩
    rcases h with h|⟨u,hu,he,hy⟩
    · exact False.elim (BF.B1 _ h)
    · have eq := BF.B2 _ _ he
      subst u; exact hy
  · intro h; exact ⟨extraKey M x p,rfl,Or.inr ⟨_,hx,rfl,h⟩⟩

theorem field_truth_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T g p : M.Num) (S : Selector M) (P : Plan M) (Old Y : M.Num→Prop) (f : Field M)
    (hf : Well M q n T f) (hEmit : Emit M S.l P.l P.rule.emit)
    (hCopy : strict M (literalKey M (addr M q n T f) p) g)
    (hRail : Y (literalKey M (addr M q n T f) p) ↔ (Old (addr M q n T f) ↔ p=M.zero)) :
    (∃ extra,FieldPlan M q n T (addr M q n T f) p extra S P ∧ ExtraTruth M g extra Y) ↔
      (p=M.zero ↔ FieldTruth M q n T S P Old f) := by
  classical
  let BF:=basic_facts M HV s
  have h20 : nv M 2≠M.zero := (oneDistinct BF HV s).2.1
  simp only [field_choice_iff M HV s q n T _ _ S P f hf]
  cases f with
  | state c=>exact const_truth M g p _ Y
  | input h=>exact const_truth M g p _ Y
  | head t h=>exact const_truth M g p _ Y
  | outLen l=>exact const_truth M g p _ Y
  | cell t h b=>
    by_cases he:h=OldHead M S t
    · simp [FieldChoice,FieldTruth,he]
      exact const_truth M g p _ Y
    · simp [FieldChoice,FieldTruth,he]
      exact (copy_truth M HV s g _ p Y hCopy).trans (hRail.trans Iff.comm)
  | outBit l=>
    simp only [FieldChoice,FieldTruth]
    by_cases hlt:strict M l S.l
    · have hne : l≠S.l := hlt.2
      have hn : ¬ M.le P.l l := by
        rcases hEmit with ⟨_,he⟩|⟨_,he⟩
        · rw [he]; exact fun hh=>hne (BF.B7 _ _ hlt.1 hh)
        · rw [he]; exact fun hh=>not_suc_le_self BF _ (le_trans BF HV s _ _ _ hh hlt.1)
      simp only [hlt,hne,hn,true_and,false_and,false_or,or_false]
      exact (copy_truth M HV s g _ p Y hCopy).trans (hRail.trans Iff.comm)
    · by_cases he:l=S.l
      · subst l
        by_cases h0:P.rule.emit=M.zero
        · have hlen : P.l=S.l := by rcases hEmit with ⟨_,h⟩|⟨h,_⟩; exact h; contradiction
          have h2:P.rule.emit≠nv M 2 := by rw [h0]; exact Ne.symm h20
          simp [hlt,h0,Ne.symm h20,hlen,
            le_refl BF]
          exact (const_truth M g p False Y).trans (by simp)
        · have hlen : P.l=suc M S.l := by rcases hEmit with ⟨h,_⟩|⟨_,h⟩; contradiction; exact h
          have htail : ¬M.le P.l S.l := by rw [hlen]; exact not_suc_le_self BF _
          simp [hlt,h0,htail]
          exact const_truth M g p _ Y
      · have htail : M.le P.l l := by
          have hl : strict M S.l l := by
            rcases BF.B10 S.l l with h|h
            · exact ⟨h,Ne.symm he⟩
            · exact False.elim (hlt ⟨h,he⟩)
          rcases hEmit with ⟨_,h⟩|⟨_,h⟩
          · rw [h]; exact hl.1
          · rw [h]; exact suc_le_of_strict BF _ _ hl
        simp only [hlt,he,htail,false_and,true_and,false_or,or_false]
        exact (const_truth M g p False Y).trans (by simp)

end ATGPaperIIINativeFieldTruth
#print axioms ATGPaperIIINativeFieldTruth.addr_raw_bound
#print axioms ATGPaperIIINativeFieldTruth.const_truth
#print axioms ATGPaperIIINativeFieldTruth.copy_truth
#print axioms ATGPaperIIINativeFieldTruth.field_truth_iff
