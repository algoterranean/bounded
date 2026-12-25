import PaperIPumpingLargerPair1075
import PaperIPumpingParent1075
import PaperIPumpingFactor1075

namespace ATG.PaperIPumpingNested1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBareLaws ATGPaperIIICNBarePow
open ATG.PaperIPumpingNumericCode1074 ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingParent1075 ATG.PaperIPumpingFactor1075
open ATG.PaperIPumpingLiteral1072 ATG.GuardedResourcePrograms PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
def nestedFormula : Formula :=
  (imp (le (free 1) (free 0))
    (all (free 2) fun v=>imp (lt v (free 2)) (imp (atRow (free 2) (free 0) v 0)
      (all (free 3) fun i=>all (free 3) fun k=>imp (spanF (free 3) v i k 1)
        (and (le (free 4) i) (le k (free 5))))))) 0

def nestedEnv (M:Model)(start N C lo hi:M.Num):NEnv M :=
  push start (push N (push C (push lo (fun _=>hi))))

theorem nested_sem (M:Model)(t start N C lo hi:M.Num)(R P:M.Str):
    Eval M (push t (nestedEnv M start N C lo hi)) (pairEnv R P) nestedFormula ↔
    (M.le start t → ∀ j,strict M j N → row M N t j R → ∀ i k,Span M C P j i k→ M.le lo i∧M.le k hi) := by
  simp only [nestedFormula,nestedEnv,pairEnv,Span,Field,spanF,fieldF,atRow,addr,row,
    imp,all,le,lt,bit,PaperI.NativeFormula.and,free,idxM,pbit,pairE,pairT_model,numeral,
    evalNatTerm_generic,nv,Eval,evalTerm,push,strict,if_true,if_false,Nat.one_ne_zero,add]
  constructor
  · intro H ht v hv hr i k hs
    exact H ht v hv.1 hv hr i hs.1.1 k hs.2.1 hs
  · intro H ht v _ hv hr i _ k _ hs
    exact H ht v hv hr i k hs

variable {M:Model} (F:BasicFacts M)(HV:Satisfies M V0.Axiom)(S:SEnv M)
include F HV S
variable {q n N h:M.Num}{P W T B R:M.Str}(H:Check M q n N P W T B)
include H

theorem larger_run_nested (L:LargerRun M q n N h P R) {start finish u v lo hi lo' hi':M.Num}
    (hf:M.le finish h)(hs:M.le start finish)
    (hu:strict M u N)(hv:strict M v N)
    (hU:row M N start u R)(hV:row M N finish v R)
    (hSpanU:Span M (capM M q n N) P u lo hi)
    (hSpanV:Span M (capM M q n N) P v lo' hi') :
    M.le lo lo'∧M.le hi' hi := by
  let ns:=nestedEnv M start N (capM M q n N) lo hi
  let ss:=pairEnv R P
  have he (t:M.Num):Eval M (push t ns) ss nestedFormula ↔
      (M.le start t → ∀ j,strict M j N → row M N t j R → ∀ i k,
        Span M (capM M q n N) P j i k→ M.le lo i∧M.le k hi):=
    nested_sem M t start N _ lo hi R P
  have hI:Eval M (push finish ns) ss nestedFormula := by
    apply bounded_induction F HV nestedFormula ns ss finish
    · apply (he M.zero).mpr
      intro h0 j hj hJ i k hS
      have hz:start=M.zero:=F.B7 _ _ h0 (F.B9 _)
      subst start
      have ho:=oneHot_equal (L.2.1 M.zero (F.B9 _)) hu hj hU hJ
      subst j
      have h1:=field_unique' F HV S H hu 1 (by decide) hS.1 hSpanU.1
      have h2:=field_unique' F HV S H hu 2 (by decide) hS.2 hSpanU.2
      subst i;subst k
      exact ⟨le_refl F _,le_refl F _⟩
    · intro t ht IH
      apply (he (suc M t)).mpr
      intro hs' j hj hJ i k hS
      have htH :=strict_le_trans F HV S _ _ _ ht hf
      rcases (le_suc_split F _ _).mp hs' with hsT|hsT
      · obtain ⟨b,d,hA,_,_⟩:=at_exists F HV S H L htH.1
        obtain ⟨a,c,hSpan,hd⟩:=hA.2.2
        have hPrior: M.le lo a∧M.le c hi :=(he t).mp IH hsT b hA.1 hA.2.1 a c hSpan
        obtain ⟨e,_,_,hE⟩:=span_len_exists F HV S H hj
        have hB:At M q n N P R (suc M t) j e:=⟨hj,hJ,hE⟩
        rcases at_step F HV S H L htH hA hB with ⟨heq,_,_⟩|⟨hLt,_,_,hPar⟩
        · subst j
          have h1:=field_unique' F HV S H hA.1 1 (by decide) hS.1 hSpan.1
          have h2:=field_unique' F HV S H hA.1 2 (by decide) hS.2 hSpan.2
          subst i;subst k
          exact hPrior
        · have hj0:j≠M.zero:=by
            intro hz
            have hb0:M.le b M.zero:=hz ▸ hLt.1
            exact hLt.2 ((F.B7 _ _ hb0 (F.B9 _)).trans hz.symm)
          obtain ⟨h1,h2,_⟩:=parent_contains F HV S H j b i k a c hj hj0 (Or.inr ⟨hj0,hPar⟩) hS hSpan
          exact ⟨le_trans F HV S _ _ _ hPrior.1 h1,le_trans F HV S _ _ _ h2 hPrior.2⟩
      · have hTime:M.le start h:=hsT.symm ▸ le_trans F HV S _ _ _ (suc_le_of_strict F _ _ ht) hf
        have hEq:=oneHot_equal (L.2.1 start hTime) hu hj hU (hsT.symm ▸ hJ)
        subst j
        have h1:=field_unique' F HV S H hu 1 (by decide) hS.1 hSpanU.1
        have h2:=field_unique' F HV S H hu 2 (by decide) hS.2 hSpanU.2
        subst i;subst k
        exact ⟨le_refl F _,le_refl F _⟩
  exact (he finish).mp hI hs v hv hV lo' hi' hSpanV

#print axioms nested_sem
#print axioms larger_run_nested
end
end ATG.PaperIPumpingNested1076
