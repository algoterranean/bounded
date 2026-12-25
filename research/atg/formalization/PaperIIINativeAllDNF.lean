import PaperIIINativeAllEdge

namespace ATGPaperIIINativeAllDNF
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativeSelectorEdgeSound
open ATGPaperIIINativePlan ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllEdge
open ATG.GuardedResourcePrograms

def ExtraTruth (M : Model) (g extra : M.Num) (Y : M.Num→Prop) : Prop :=
  extra=M.zero ∨ ∃ u,strict M u g ∧ extra=suc M u ∧ Y u

theorem extra_truth_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (g extra : M.Num) (he : M.le extra g) (Y : M.Num→Prop) :
    (∀ u,strict M u g→extra=suc M u→Y u) ↔ ExtraTruth M g extra Y := by
  classical
  let BF:=basic_facts M HV s
  constructor
  · intro H
    by_cases h:extra=M.zero
    · exact Or.inl h
    · obtain ⟨u,_,hu⟩ := BF.B12 extra h
      have hlt : strict M u g := by
        apply (BF.B11 _ _).mp at he
        rw [←hu] at he
        exact ⟨le_of_suc_le_suc BF _ _ he.1,fun e=>he.2 (congrArg (suc M) e)⟩
      exact Or.inr ⟨u,hlt,hu.symm,H u hlt hu.symm⟩
  · intro H u hu h
    rcases H with he|⟨v,hv,he,hY⟩
    · exact False.elim (BF.B1 _ (h.symm.trans he))
    · have eq := BF.B2 _ _ (h.symm.trans he)
      subst v; exact hY

/-- A genuine complete physical update choice, rather than a condition on
    abstractly postulated next row bits. The only remaining hypotheses
    are the valid old row, dual-rail invariant and polynomial coordinate
    bounds. All static plan components are proved to exist uniquely. -/
theorem native_all_bit_DNF (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n : NEnv M) (s : SEnv M) (z y p : M.Num)
    (hq : n 2=nv M C.q) (hy : M.le y (n 0)) (hp' : M.le p M.one)
    (Old Y : M.Num→Prop)
    (shape : LocalShape M (n 2) (n 3) (n 4) z Old)
    (rails : ∀ x p,M.le p M.one→(Y (literalKey M x p) ↔ (Old x ↔ p=M.zero)))
    (bounds : ∀ S,StaticSelected M (n 2) (n 3) (n 4) z (s 0) S→
      SelectorBound M (n 5) S ∧
      (∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→
        M.le x (n 0) ∧ strict M (literalKey M x p) (n 0)) ∧
      (∀ P extra,PlanFor M C (n 3) S P→FieldPlan M (n 2) (n 3) (n 4) y p extra S P→
        M.le extra (n 0) ∧ strict M (clauseKey M S extra) (n 0))) :
    ∃ S P,Selected M (n 2) (n 3) (n 4) z (s 0) Old S ∧ PlanFor M C (n 3) S P ∧
      ((∃ clause,strict M clause (n 0) ∧ Edge M (nativeAllOr C) n s z clause (literalKey M y p) ∧
        ∀ u,strict M u (n 0)→Edge M nativeSelectorAnd n s z u clause→Y u) ↔
       ∃ extra,FieldPlan M (n 2) (n 3) (n 4) y p extra S P ∧ ExtraTruth M (n 0) extra Y) := by
  let BF := basic_facts M HV s
  obtain ⟨S,hS⟩ := selected_exists BF HV s (n 2) (n 3) (n 4) z (s 0) Old shape
  have hs := ((selected_dnf M HV s _ _ _ _ _ S Old).mp hS).1
  have Hs : StaticSelected M (nv M C.q) (n 3) (n 4) z (s 0) S := hq ▸ hs
  obtain ⟨P,hPb,hP,hPU⟩ := plan_total_unique BF HV s E0 C hp (n 3) (n 4) z (s 0) S Hs
  obtain ⟨⟨hd,hw0,hw1,hia,hm0,hm1,hem⟩,hh,h0,h1,hl⟩ := hPb
  have hb : ModelPlanBounds M (n 2) (n 3) z P := by
    refine ⟨?_,hw0,hw1,hia,hm0,hm1,hem,hh,h0,h1,hl⟩
    rw [hq,← nv_suc]
    exact hd
  refine ⟨S,P,hS,hP,?_⟩
  constructor
  · rintro ⟨cl,hcl,ho,hA⟩
    obtain ⟨A,hAb,Q,hQb,y',hy',p',hp',extra,he,hclEq,heq,hsA,hPlan,hF⟩ :=
      (nativeAllOr_sem M C n s z cl (literalKey M y p)).mp ho
    have hPair := pairM_injective BF HV s _ _ _ _ heq
    have hyEq:y=y' := hPair.1
    have hpEq:p=p' := hPair.2
    subst y' p' cl
    obtain ⟨_,bound,_⟩ := bounds A hsA
    obtain ⟨hPicked,hExtra⟩ := (native_clause_selected M HV n s z extra A hAb he Old Y rails bound hsA).mp hA
    have heA := selected_unique BF HV s _ _ _ _ _ _ shape A S hPicked hS
    subst A
    have heP := hPU Q hPlan
    subst Q
    exact ⟨extra,hF,(extra_truth_iff M HV s _ _ he Y).mp hExtra⟩
  · rintro ⟨extra,hField,hExtra⟩
    obtain ⟨hSb,bd,fieldbd⟩ := bounds S hs
    obtain ⟨he,hcl⟩ := fieldbd P extra hP hField
    refine ⟨clauseKey M S extra,hcl,?_,?_⟩
    · exact (nativeAllOr_sem M C n s z _ _).mpr
        ⟨S,hSb,P,hb,y,hy,p,hp',extra,he,rfl,rfl,hs,hP,hField⟩
    · exact (native_clause_selected M HV n s z extra S hSb he Old Y rails bd hs).mpr
        ⟨hS,(extra_truth_iff M HV s _ _ he Y).mpr hExtra⟩

end ATGPaperIIINativeAllDNF
#print axioms ATGPaperIIINativeAllDNF.extra_truth_iff
#print axioms ATGPaperIIINativeAllDNF.native_all_bit_DNF
