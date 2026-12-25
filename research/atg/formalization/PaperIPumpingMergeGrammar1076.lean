import PaperIPumpingMergeSemantics1076
import PaperIPumpingCopyLinkOrder1076
import PaperIPumpingCopyLabels1076

/-! Actual grammar-rule transfer for the local merged rows. At a
rewired edge the old child label is preserved by the checked equal-label
upper/lower nodes. All grammar bits remain literal old T/B bits. -/
namespace ATG.PaperIPumpingFieldMerge1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.GuardedResourcePrograms ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingSpan1073 ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyLinks1076 ATG.PaperIPumpingCopyLabels1076
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem old_leaf_rule {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (r a i e:M.Num)(hr:strict M r h)
    (ha:Label M (capM M q n h) P r a)
    (hspan:Span M (capM M q n h) P r i e)
    (hb:Field M (capM M q n h) P r 6 M.zero):
    e=suc M i∧((M.bit i F∧M.bit (pairM M a M.one) T)∨
      (¬M.bit i F∧M.bit (pairM M a M.zero) T)):=by
  obtain ⟨a',ha',i',hi',e',he',p,hp,l,hl,r',hr',b,hb',hA,hI,hE,hP,hL,hR,hB,haq,hie,hen,hbranch,hpar⟩:=HC.2.2.2.2 r hr
  have hEq:=field_unique' A HV ss HC hr 0 (by decide) ha ⟨ha',hA⟩
  have hiEq:=field_unique' A HV ss HC hr 1 (by decide) hspan.1 ⟨hi',hI⟩
  have heEq:=field_unique' A HV ss HC hr 2 (by decide) hspan.2 ⟨he',hE⟩
  have hbEq:=field_unique' A HV ss HC hr 6 (by decide) hb ⟨hb',hB⟩
  subst a';subst i';subst e';subst b
  rcases hbranch with hLeaf|⟨hbad,_⟩
  · exact hLeaf.2
  · exact False.elim ((one_positive A HV ss).2 hbad)

theorem leaf_rule_transfer {q n h:M.Num}{P F T B W:M.Str}(HC:Check M q n h P F T B)
    (r a i e i':M.Num)(hr:strict M r h)
    (ha:Label M (capM M q n h) P r a)
    (hspan:Span M (capM M q n h) P r i e)
    (hb:Field M (capM M q n h) P r 6 M.zero)
    (hbit:M.bit i' W↔M.bit i F):
    (M.bit i' W∧M.bit (pairM M a M.one) T)∨(¬M.bit i' W∧M.bit (pairM M a M.zero) T):=by
  have h:=(old_leaf_rule A HV ss HC r a i e hr ha hspan hb).2
  rwa [hbit]

theorem label_lt {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (r a:M.Num)(hr:strict M r h)(hA:Label M (capM M q n h) P r a):strict M a q:=by
  obtain ⟨v,hv,hV⟩:=label_exists A HV ss HC hr
  exact (field_unique' A HV ss HC hr 0 (by decide) hA hV).symm ▸ hv

theorem old_binary_rule {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (r a:M.Num)(hr:strict M r h)
    (ha:Label M (capM M q n h) P r a)
    (hb:Field M (capM M q n h) P r 6 M.one):
    ∃ l r' al ar,strict M l h∧strict M r' h∧
      Field M (capM M q n h) P r 4 l∧Field M (capM M q n h) P r 5 r'∧
      Label M (capM M q n h) P l al∧Label M (capM M q n h) P r' ar∧
      M.bit (idxM M a al ar) B:=by
  obtain ⟨a',ha',i,hi,e,he,p,hp,l,hl,r',hr',b,hb',hA,hI,hE,hP,hL,hR,hB,haq,hie,hen,hbranch,hpar⟩:=HC.2.2.2.2 r hr
  have hEq:=field_unique' A HV ss HC hr 0 (by decide) ha ⟨ha',hA⟩
  have hbEq:=field_unique' A HV ss HC hr 6 (by decide) hb ⟨hb',hB⟩
  subst a';subst b
  rcases hbranch with ⟨hbad,_⟩|⟨_,hjl,hlN,hjr,hrN,hlr,hLP,hRP,hLI,hRE,x,hx,aL,haL,aR,haR,hLX,hRX,hLA,hRA,hGrammar⟩
  · exact False.elim ((one_positive A HV ss).2 hbad.symm)
  · exact ⟨l,r',aL,aR,hlN,hrN,⟨hl,hL⟩,⟨hr',hR⟩,⟨haL,hLA⟩,⟨haR,hRA⟩,hGrammar⟩

theorem binary_rule_transfer {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b common n' N' t l r label tag j src:M.Num)(O S L:M.Str)
    (ha:strict M a h)(hb:strict M b h)
    (hA:Label M (capM M q n h) P a common)(hB:Label M (capM M q n h) P b common)
    (hO:OriginTable M D k O)(horig:M.bit (originIdx M t tag j src) O)
    (hLabel:Label M (capM M q n h) P src label)
    (hBranch:Field M (capM M q n h) P src 6 M.one)
    (hEL:NewEdge M h k a b P O t (nv M 4) l)(hER:NewEdge M h k a b P O t (nv M 5) r):
    ∃ al ar,M.le al (capM M q n' N')∧M.le ar (capM M q n' N')∧
      mfield M h k (capM M q n h) O P S L l 0 al∧mfield M h k (capM M q n h) O P S L r 0 ar∧
      M.bit (idxM M label al ar) B:=by
  have hsrc:=((hO _ _ _ _).mp horig).2.2.2.1
  obtain ⟨ol,orr,al,ar,hol,horr,hOL,hOR,hAL,hAR,hGrammar⟩:=
    old_binary_rule A HV ss HC src label hsrc hLabel hBranch
  refine ⟨al,ar,le_trans A HV ss _ _ _ (label_lt A HV ss HC ol al hol hAL).1 (span_bounds M HV ss q n' N').2.1,
    le_trans A HV ss _ _ _ (label_lt A HV ss HC orr ar horr hAR).1 (span_bounds M HV ss q n' N').2.1,?_,?_,hGrammar⟩
  · apply edge_preserves_label A HV ss HC D k a b t (nv M 4) l al common O S L ha hb hA hB hO hEL
    intro tag' j' src' d hOrig hd hFld
    have e:=origin_unique A HV ss D k t tag j src tag' j' src'
      ((hO _ _ _ _).mp horig).2.2.2.2 ((hO _ _ _ _).mp hOrig).2.2.2.2
    obtain ⟨_,_,he⟩:=e
    subst src'
    have hdC:=le_trans A HV ss _ _ _ hd.1 (span_bounds M HV ss q n h).2.2
    have he:=field_unique' A HV ss HC hsrc 4 (by decide) ⟨hdC,hFld⟩ hOL
    subst d
    exact hAL
  · apply edge_preserves_label A HV ss HC D k a b t (nv M 5) r ar common O S L ha hb hA hB hO hER
    intro tag' j' src' d hOrig hd hFld
    have e:=origin_unique A HV ss D k t tag j src tag' j' src'
      ((hO _ _ _ _).mp horig).2.2.2.2 ((hO _ _ _ _).mp hOrig).2.2.2.2
    obtain ⟨_,_,he⟩:=e
    subst src'
    have hdC:=le_trans A HV ss _ _ _ hd.1 (span_bounds M HV ss q n h).2.2
    have he:=field_unique' A HV ss HC hsrc 5 (by decide) ⟨hdC,hFld⟩ hOR
    subst d
    exact hAR

#print axioms old_leaf_rule
#print axioms leaf_rule_transfer
#print axioms label_lt
#print axioms old_binary_rule
#print axioms binary_rule_transfer
end
end ATG.PaperIPumpingFieldMerge1076
