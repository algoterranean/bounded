import GrammarTreeBundle

/-! Closed literal N_tree with actual full packed positive parse trees. -/
namespace ATG.GrammarClosedTree
open ATG.TwoSorted FullFormula ATG.GrammarClosed ATG.GrammarBundle
open ATG.GrammarBundleCut ATG.GrammarTreeBundle ATG.GrammarRecords ATG.GrammarCYK
open ATG.GrammarArbitraryCYK ATG.GrammarRuleProjection
open ATG.PowerGrammarHorizon ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.MonotoneTV0 ATG.StandardV0
noncomputable section

def TreeTotalProp (M : Model) : Prop :=
  ∃ q w m e z : M.Num,∃ D G W T B : M.Str,
    Valid M q w m e z D G W T B ∧
      ∀ a F,Marked M a F →
        (Eval M (fun _=>a) (fun _=>F) P2Raw ↔
          ∃ P : M.Str,Eval M (N M q w m e z a) (S M D G W T B P F) tree)

def treeAt : Formula := subBound innerN innerS tree
def targetAt : Formula := subBound (fun _=>.var 0) (fun _=>0) P2Raw

def TreeTotalSentence : FullFormula := someNum 5 (someStr 5
  (.and (.bounded validAt) (.allN (.allS (.implies (.bounded markedAt)
    (.and (.implies (.bounded targetAt) (.someS (.bounded treeAt)))
      (.implies (.someS (.bounded treeAt)) (.bounded targetAt))))))))

def N_tree : FullFormula := .not TreeTotalSentence

theorem treeAt_eval (M : Model) (q w m e z a : M.Num) (D G W T B P F : M.Str)
    (n : NEnv M) (s : SEnv M) :
    Eval M (push a (onN M q w m e z n)) (push P (push F (onS M D G W T B s))) treeAt ↔
      Eval M (N M q w m e z a) (S M D G W T B P F) tree := by
  rw [treeAt,eval_subBound,innerN_eq,innerS_eq]

theorem targetAt_eval (M : Model) (q w m e z a : M.Num) (D G W T B F : M.Str)
    (n : NEnv M) (s : SEnv M) :
    Eval M (push a (onN M q w m e z n)) (push F (onS M D G W T B s)) targetAt ↔
      Eval M (fun _=>a) (fun _=>F) P2Raw := by
  rw [targetAt,eval_subBound]; rfl

theorem TreeTotalSentence_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s TreeTotalSentence ↔ TreeTotalProp M := by
  change (∃ z e m w q : M.Num,∃ B T W G D : M.Str,
    Eval M (onN M q w m e z n) (onS M D G W T B s) validAt ∧
      ∀ a F,Eval M (push a (onN M q w m e z n)) (push F (onS M D G W T B s)) markedAt →
      (Eval M (push a (onN M q w m e z n)) (push F (onS M D G W T B s)) targetAt →
        ∃ P, Eval M (push a (onN M q w m e z n)) (push P (push F (onS M D G W T B s))) treeAt) ∧
      ((∃ P,Eval M (push a (onN M q w m e z n)) (push P (push F (onS M D G W T B s))) treeAt) →
        Eval M (push a (onN M q w m e z n)) (push F (onS M D G W T B s)) targetAt)) ↔ _
  simp only [validAt_eval,marker_eval,targetAt_eval,treeAt_eval]
  constructor
  · rintro ⟨z,e,m,w,q,B,T,W,G,D,hvalid,h⟩
    exact ⟨q,w,m,e,z,D,G,W,T,B,hvalid,fun a F hm=>⟨(h a F hm).1,(h a F hm).2⟩⟩
  · rintro ⟨q,w,m,e,z,D,G,W,T,B,hvalid,h⟩
    exact ⟨z,e,m,w,q,B,T,W,G,D,hvalid,fun a F hm=>⟨(h a F hm).mp,(h a F hm).mpr⟩⟩

theorem N_tree_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s N_tree ↔ ¬TreeTotalProp M := by
  simp only [N_tree,Holds,TreeTotalSentence_semantics]

theorem std_tree_total_false : ¬TreeTotalProp stdCanonical := by
  rintro ⟨q,w,m,e,z,D,G,W,T,B,hvalid,htotal⟩
  let empty : stdCanonical.Str := ⟨[],Or.inl rfl⟩
  have hg := (grammar_invariant stdCanonical q w m e z stdCanonical.zero D G W T B empty empty).mpr hvalid
  have hg' := (std_eval grammar q w m e z stdCanonical.zero D G W T B empty empty).mp hg
  obtain ⟨rs,hd,hR⟩ := grammar_decode hg'
  obtain ⟨a,F,C,ha,hF,hC,hl,hm,hcheck,hbad⟩ :=
    ATG.GrammarLowerStandard.decoded_CYK_error G.val q (decide ((show Nat from e)=1)) rs hd
  let F' : stdCanonical.Str := ⟨F,hF⟩
  have hFlen : a≤F.length := by omega
  obtain ⟨hq,hv⟩ := ATG.GrammarLowerStandard.decodeGrammar_valid _ _ _ _ hd
  have ht := htotal a F' ⟨hl,hm⟩
  have hP2 : Eval stdCanonical (fun _=>a) (fun _=>F') P2Raw ↔
      Eval stdModel (fun _=>a) (fun _=>F) P2Raw := by rw [std_absoluteness]; rfl
  have hDerive : Derive rs 0 (F.take a) ↔ Eval stdModel (fun _=>a) (fun _=>F) P2Raw := by
    constructor
    · intro h
      obtain ⟨P,hP,_,hp⟩ := tree_complete (q:=q) (w:=w) (m:=m) (e:=e) (z:=z)
        (D:=D.val) (G:=G.val) (W:=W.val) hv hFlen hR h
      let P' : stdCanonical.Str := ⟨P,hP⟩
      exact hP2.mp (ht.mpr ⟨P',(std_eval tree q w m e z a D G W T B P' F').mpr hp⟩)
    · intro hp
      obtain ⟨P,hP⟩ := ht.mp (hP2.mpr hp)
      exact tree_nonempty_sound ha hFlen hR
        ((std_eval tree q w m e z a D G W T B P F').mp hP)
  let X := ATG.GrammarCYK.table q a rs F
  have hX : Check q a rs F X := ATG.GrammarCYK.table_check _ _ _ _ hFlen hv
  have he := ATG.GrammarBounded.Check.unique hcheck hX 0 0 a hq ha (Nat.le_refl _)
  have hx := ATG.GrammarCYK.table_value q a rs F 0 0 a hq ha (Nat.le_refl _)
  have hx' : bitAt X 0 0 a ↔ Derive rs 0 (F.take a) := by simpa [X,slice] using hx
  exact hbad (he.trans (hx'.trans hDerive))

theorem cut_tree_total_true : TreeTotalProp canonicalCut := by
  refine ⟨qCut,wCut,mCut,eCut,zCut,dCut,ATG.GrammarCut.literalGrammar,wCertCut,tCut,bCut,
    cut_valid,?_⟩
  intro a F hm
  exact cut_tree_equivalent a F hm

theorem N_tree_TV0_independent :
    ¬Provable TV0Axiom N_tree ∧ ¬Provable TV0Axiom (.not N_tree) := by
  constructor
  · exact countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>eCut)
      (fun _=>emptyMarked) (fun h=>(N_tree_semantics _ _ _).mp h cut_tree_total_true)
  · exact countermodel_nonproof stdCanonical std_satisfies_TV0 (fun _=>stdCanonical.zero)
      (fun _=>⟨[],Or.inl rfl⟩) (fun h=>h ((N_tree_semantics _ _ _).mpr std_tree_total_false))

theorem N_tree_V0_independent :
    ¬Provable V0.Axiom N_tree ∧ ¬Provable V0.Axiom (.not N_tree) := by
  constructor
  · exact countermodel_nonproof canonicalCut canonicalCut_satisfies_V0 (fun _=>eCut)
      (fun _=>emptyMarked) (fun h=>(N_tree_semantics _ _ _).mp h cut_tree_total_true)
  · exact countermodel_nonproof stdCanonical std_satisfies_V0 (fun _=>stdCanonical.zero)
      (fun _=>⟨[],Or.inl rfl⟩) (fun h=>h ((N_tree_semantics _ _ _).mpr std_tree_total_false))

#print axioms treeAt_eval
#print axioms targetAt_eval
#print axioms TreeTotalSentence_semantics
#print axioms N_tree_semantics
#print axioms std_tree_total_false
#print axioms cut_tree_total_true
#print axioms N_tree_TV0_independent
#print axioms N_tree_V0_independent
end
end ATG.GrammarClosedTree
