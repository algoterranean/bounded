import PaperIPumpingLargerStep1075
namespace ATG.PaperIPumpingParent1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073 ATG.PaperIPumpingLarger1075
open ATGPaperIIICNBarePow

def Parent (M : Model) (C : M.Num) (P : M.Str) (j v : M.Num) : Prop :=
  (j=M.zero∧v=M.zero)∨(j≠M.zero∧Field M C P j 3 v)
def ParentLink (M : Model) (C : M.Num) (P : M.Str) (j v : M.Num) : Prop :=
  Field M C P v 6 M.one∧
    (Field M C P v 4 j∨Field M C P v 5 j)
def parentFormula : Formula :=
  (or (and (eq (free 0) zero) (eq (free 1) zero))
    (and (not (eq (free 0) zero))
      (and (le (free 1) (free 2))
        (bit (pairE (pairE (free 0) (numeral 3)) (free 1)) 0)))) 0
theorem parent_sem (M : Model) (j v C : M.Num) (P : M.Str) :
    Eval M (rectEnv j v (fun _=>C)) (fun _=>P) parentFormula ↔ Parent M C P j v := by
  simp only [parentFormula,Parent,Field,pbit,idxM,PaperI.NativeFormula.or,PaperI.NativeFormula.and,
    PaperI.NativeFormula.not,eq,le,bit,pairE,pairT_model,numeral,evalNatTerm_generic,nv,
    free,zero,Eval,evalTerm,push,rectEnv]

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (H : Check M q n N P W T B)
include H

theorem parent_actual (j : M.Num) (hj : strict M j N) (hj0 : j≠M.zero) :
    ∃ v,strict M v j ∧ Field M (capM M q n N) P j 3 v ∧ ParentLink M (capM M q n N) P j v := by
  obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr,b,hb,hA,hI,hK,hP,hL,hR,hB,haQ,hIK,hKN,hBranch,hPar⟩:=H.2.2.2.2 j hj
  obtain ⟨hpj,hpb,hpl⟩ := hPar.resolve_left hj0
  have hjC := le_trans F HV S _ _ _ hj.1 (span_bounds M HV S q n N).2.2
  have hOneC : M.le M.one (capM M q n N) :=
    le_trans F HV S _ _ _ (one_le_positive F HV S _ H.1) (span_bounds M HV S q n N).1
  exact ⟨p,hpj,⟨hp,hP⟩,⟨⟨hOneC,hpb⟩,hpl.imp (fun h=>⟨hjC,h⟩) (fun h=>⟨hjC,h⟩)⟩⟩

theorem parent_total (j : M.Num) (hj : strict M j N) :
    ∃ v,strict M v N ∧ Parent M (capM M q n N) P j v := by
  by_cases he:j=M.zero
  · exact ⟨M.zero,he ▸ hj,Or.inl ⟨he,rfl⟩⟩
  · obtain ⟨v,hv,hF,_⟩ := parent_actual F HV S H j hj he
    exact ⟨v,strict_le_trans F HV S _ _ _ hv hj.1,Or.inr ⟨he,hF⟩⟩

theorem parent_unique (j v v' : M.Num) (hj : strict M j N)
    (hV : Parent M (capM M q n N) P j v) (hV' : Parent M (capM M q n N) P j v') : v=v' := by
  rcases hV with ⟨h0,rfl⟩|⟨hn,hf⟩ <;> rcases hV' with ⟨h0',rfl⟩|⟨hn',hf'⟩
  · rfl
  · exact False.elim (hn' h0)
  · exact False.elim (hn h0')
  · exact field_unique' F HV S H hj 3 (by decide) hf hf'

theorem parent_nonroot (j v : M.Num) (hj : strict M j N) (hj0 : j≠M.zero)
    (hP : Parent M (capM M q n N) P j v) :
    strict M v j ∧ ParentLink M (capM M q n N) P j v := by
  obtain ⟨v',hv,hF,hL⟩ := parent_actual F HV S H j hj hj0
  have hE := parent_unique F HV S H j v v' hj hP (Or.inr ⟨hj0,hF⟩)
  subst v'
  exact ⟨hv,hL⟩

theorem parent_graph :
    ∃ D : M.Str,M.le (M.length D) (M.mul N N) ∧
      ∀ j v,strict M j N → strict M v N →
        (row M N j v D↔Parent M (capM M q n N) P j v) := by
  obtain ⟨D,hD,h⟩ := rect_emit F HV S N N (fun _=>capM M q n N) (fun _=>P) parentFormula
  exact ⟨D,hD,fun j v hj hv=>(h j v hj hv).trans (parent_sem M j v _ P)⟩

theorem parent_valid (D : M.Str) (hD : M.le (M.length D) (M.mul N N))
    (hG : ∀ j v,strict M j N → strict M v N → (row M N j v D↔Parent M (capM M q n N) P j v)) :
    ∀ j,strict M j N → OneHot M N j D := by
  intro j hj
  obtain ⟨v,hv,hP⟩ := parent_total F HV S H j hj
  exact ⟨v,hv,(hG j v hj hv).mpr hP,fun v' hv' h=>parent_unique F HV S H j v' v hj ((hG j v' hj hv').mp h) hP⟩

theorem parent_spans (j v : M.Num) (hj : strict M j N) (hj0 : j≠M.zero)
    (hP : Parent M (capM M q n N) P j v) :
    ∃ i k l r s,Fork M (capM M q n N) N P v i k l r s ∧
      ((j=l ∧ Span M (capM M q n N) P j i s ∧ strict M s k)∨
       (j=r ∧ Span M (capM M q n N) P j s k ∧ strict M i s)) := by
  obtain ⟨hv,hLink⟩ := parent_nonroot F HV S H j v hj hj0 hP
  have hvN := strict_le_trans F HV S _ _ _ hv hj.1
  rcases leaf_or_fork F HV S H hvN with hLeaf|⟨i,k,l,r,s,hFork,hvl,hvr,hlr,hLS,hRS,hLP,hRP⟩
  · exact False.elim ((one_positive F HV S).2 (field_unique' F HV S H hvN 6 (by decide) hLeaf hLink.1))
  · refine ⟨i,k,l,r,s,hFork,?_⟩
    rcases hLink.2 with hL|hR
    · have he := field_unique' F HV S H hvN 4 (by decide) hL hFork.2.2.1
      exact Or.inl ⟨he,he.symm ▸ hLS,(span_valid F HV S H hFork.2.2.2.2.2.1 hRS).1⟩
    · have he := field_unique' F HV S H hvN 5 (by decide) hR hFork.2.2.2.1
      exact Or.inr ⟨he,he.symm ▸ hRS,(span_valid F HV S H hFork.2.2.2.2.1 hLS).1⟩

theorem parent_contains (j v i k i' k' : M.Num) (hj : strict M j N) (hj0 : j≠M.zero)
    (hP : Parent M (capM M q n N) P j v)
    (hS : Span M (capM M q n N) P j i k)
    (hS' : Span M (capM M q n N) P v i' k') :
    M.le i' i∧M.le k k'∧(strict M i' i∨strict M k k') := by
  have hv := (parent_nonroot F HV S H j v hj hj0 hP).1
  have hvN := strict_le_trans F HV S _ _ _ hv hj.1
  obtain ⟨a,b,l,r,s,hFork,hChild⟩ := parent_spans F HV S H j v hj hj0 hP
  have hI := field_unique' F HV S H hvN 1 (by decide) hS'.1 hFork.2.1.1
  have hK := field_unique' F HV S H hvN 2 (by decide) hS'.2 hFork.2.1.2
  subst i'; subst k'
  rcases hChild with ⟨he,hSpan,hlt⟩|⟨he,hSpan,hlt⟩
  · have hI := field_unique' F HV S H hj 1 (by decide) hS.1 hSpan.1
    have hK := field_unique' F HV S H hj 2 (by decide) hS.2 hSpan.2
    subst i; subst k
    exact ⟨le_refl F _,hlt.1,Or.inr hlt⟩
  · have hI := field_unique' F HV S H hj 1 (by decide) hS.1 hSpan.1
    have hK := field_unique' F HV S H hj 2 (by decide) hS.2 hSpan.2
    subst i; subst k
    exact ⟨hlt.1,le_refl F _,Or.inl hlt⟩

#print axioms parent_sem
#print axioms parent_actual
#print axioms parent_total
#print axioms parent_unique
#print axioms parent_nonroot
#print axioms parent_graph
#print axioms parent_valid
#print axioms parent_spans
#print axioms parent_contains
end ATG.PaperIPumpingParent1075
