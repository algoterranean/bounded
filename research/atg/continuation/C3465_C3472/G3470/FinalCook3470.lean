import GraphCook3470

set_option maxHeartbeats 3000000
namespace G3470
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open scoped Classical

-- Complete known-parameter graph, with old literal syntax, bounded
-- descriptor/word lengths, and correctness for ALL graph witnesses.
theorem all_param_graph_cook (M:Model)(H:Satisfies M V0.Axiom)
    (p:Formula)(k m:Nat)(hk:2≤k)(hp:formulaScoped m k p)
    (n:NEnv M)(s s':SEnv M)
    (hN:∀i,i<m→M.length (s' (k+i))=n i)
    (hS:Agree k s' s)(S r:M.Num)
    (h2:M.le (nv M 2) S)(hW:M.le (suc M r) S)(hr:M.le r S)
    (h0:M.le M.zero S)(hs:∀i,M.le (M.length (s' i)) S) :
    (∃ Z V:M.Str,rawCookGraph M s' (remap k p) S r M.zero M.zero M.zero Z V) ∧
    (∀ Z V:M.Str,rawCookGraph M s' (remap k p) S r M.zero M.zero M.zero Z V→
      MarkedI M V ∧ (OrdinarySatI M V↔
        ∃ T:M.Str,M.length T=suc M r∧Eval M n (replaceTrace M s T) p)) := by
  obtain ⟨he,hc⟩ := exact_rawCook_graph M H s' (remap k p) (erase_noSE _) S r
    M.zero M.zero M.zero h2 hW hr h0 h0 h0 hs
  refine ⟨he,?_⟩
  intro Z V h
  have hb:=hc Z V h
  refine ⟨hb.1,hb.2.trans ?_⟩
  exact exists_congr (fun T=>and_congr_right (fun _=>remap_exact M H p k m hk hp n s s' hN hS T _))

-- Actual ordinary Val challenge needs only a single additional length bit.
-- Both polarities of SAT can thus be decided by a local bounded receipt
-- for an actual marked formula, given a common correct sign.
theorem local_sat_sign {α : Type} (P : α→Prop) (B : α→Prop) (yes no : Prop)
    (hb:∀ w,P w→B w) (hcase:∀w,B w→(yes ∧ ∃a,P a)∨(no∧¬P w))
    (hdummy:∃w,B w) (hexcl:yes→no→False) :
    (yes ↔ ∃a,P a) ∧ (no ↔ ¬∃a,P a) := by
  obtain ⟨u,hu⟩:=hdummy
  constructor
  · constructor
    · intro hy
      rcases hcase u hu with ⟨_,h⟩|⟨hn,_⟩
      · exact h
      · exact False.elim (hexcl hy hn)
    · rintro ⟨a,ha⟩
      rcases hcase a (hb a ha) with ⟨hy,_⟩|⟨_,hn⟩
      · exact hy
      · exact False.elim (hn ha)
  · constructor
    · intro hn h
      obtain ⟨a,ha⟩:=h
      rcases hcase a (hb a ha) with ⟨hy,_⟩|⟨_,hbad⟩
      · exact hexcl hy hn
      · exact hbad ha
    · intro h
      rcases hcase u hu with ⟨_,hy⟩|⟨hn,_⟩
      · exact False.elim (h hy)
      · exact hn

#print axioms all_param_graph_cook
#print axioms local_sat_sign
end G3470
