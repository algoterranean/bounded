import PaperIPumpingAncestry1075

namespace ATG.PaperIPumpingAncestorSpan1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingAncestry1075

def containsFormula : Formula :=
  (imp (le (free 0) (free 1))
    (all (free 2) fun v=>imp (lt v (free 2)) (imp (atRow (free 2) (free 0) v 0)
      (all (free 3) fun i=>all (free 3) fun k=>imp (spanF (free 3) v i k 1)
        (and (le i (free 4)) (le (free 5) k)))))) 0

def containsEnv (M : Model) (h N C i k : M.Num) : NEnv M :=
  push h (push N (push C (push i (fun _=>k))))
def containsStr (M : Model) (A P : M.Str) : SEnv M := fun i=>if i=0 then A else P

theorem contains_sem (M : Model) (t h N C lo hi : M.Num) (A P : M.Str) :
    Eval M (push t (containsEnv M h N C lo hi)) (containsStr M A P) containsFormula ↔
      (M.le t h → ∀ v,strict M v N → row M N t v A →
        ∀ i k,Span M C P v i k → M.le i lo ∧ M.le hi k) := by
  simp only [containsFormula,containsEnv,containsStr,Span,Field,spanF,fieldF,atRow,addr,row,
    imp,all,le,lt,bit,PaperI.NativeFormula.and,free,idxM,pbit,pairE,pairT_model,numeral,
    evalNatTerm_generic,nv,Eval,evalTerm,push,strict,if_true,if_false,Nat.one_ne_zero,add]
  constructor
  · intro H ht v hv hr i k hs
    exact H ht v hv.1 hv hr i hs.1.1 k hs.2.1 hs
  · intro H ht v _ hv hr i _ k _ hs
    exact H ht v hv hr i k hs

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem ancestor_span_contains (start h lo hi : M.Num) (D A : M.Str)
    (hStart : strict M start N)
    (hSpan : Span M (capM M q n N) P start lo hi)
    (hG : ∀ j v,strict M j N → strict M v N →
      (row M N j v D↔Parent M (capM M q n N) P j v))
    (HR : RunI M N start h D D A (fun _=>False)) :
    ∀ t,M.le t h → ∀ v,strict M v N → row M N t v A →
      ∀ i k,Span M (capM M q n N) P v i k → M.le i lo ∧ M.le hi k := by
  let ns:=containsEnv M h N (capM M q n N) lo hi
  let ss:=containsStr M A P
  have he (t : M.Num) : Eval M (push t ns) ss containsFormula ↔
      (M.le t h → ∀ v,strict M v N → row M N t v A →
        ∀ i k,Span M (capM M q n N) P v i k → M.le i lo ∧ M.le hi k) :=
    contains_sem M t h N _ lo hi A P
  intro t
  apply (he t).mp
  apply induction_at F HV containsFormula ns ss
  · apply (he M.zero).mpr
    intro h0 v hv hV i k hs
    obtain ⟨c,hc,hC,huni⟩ := HR.2.2.1 M.zero h0
    have he := (huni v hv hV).trans (huni start hStart HR.2.1).symm
    subst v
    have h1 := field_unique' F HV S HC hStart 1 (by decide) hs.1 hSpan.1
    have h2 := field_unique' F HV S HC hStart 2 (by decide) hs.2 hSpan.2
    subst i;subst k
    exact ⟨le_refl F _,le_refl F _⟩
  · intro t IH
    apply (he (suc M t)).mpr
    intro ht v hv hV i k hs
    have ht' := strict_le_trans F HV S _ _ _ ((F.B11 _ _).mp (le_refl F _)) ht
    obtain ⟨u,hu,hU,_⟩ := HR.2.2.1 t ht'.1
    have hPar := (hG u v hu hv).mp ((HR.2.2.2 t ht' u hu v hv hU hV).2 (fun a=>a))
    obtain ⟨i',k',hs',_,_⟩ := span_exists F HV S HC hu
    have hIH := (he t).mp IH ht'.1 u hu hU i' k' hs'
    by_cases hu0:u=M.zero
    · have hv0 := parent_unique F HV S HC u v M.zero hu hPar (Or.inl ⟨hu0,rfl⟩)
      have hEq := hu0.trans hv0.symm
      have hsU : Span M (capM M q n N) P u i k := hEq.symm ▸ hs
      have h1 := field_unique' F HV S HC hu 1 (by decide) hsU.1 hs'.1
      have h2 := field_unique' F HV S HC hu 2 (by decide) hsU.2 hs'.2
      subst i;subst k
      exact hIH
    · have hh := parent_contains F HV S HC u v i' k' i k hu hu0 hPar hs' hs
      exact ⟨le_trans F HV S _ _ _ hh.1 hIH.1,le_trans F HV S _ _ _ hIH.2 hh.2.1⟩

#print axioms contains_sem
#print axioms ancestor_span_contains
end ATG.PaperIPumpingAncestorSpan1075
