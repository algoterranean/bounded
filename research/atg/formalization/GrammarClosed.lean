import GrammarBundleCut

namespace ATG.GrammarClosed
open ATG.TwoSorted FullFormula ATG.GrammarBundle ATG.GrammarBundleCut
open ATG.MonotoneTV0 ATG.StandardV0 ATG.NonstandardArithmetic
open ATG.NonstandardStrings ATG.CanonicalStrings

def N (M : Model) (q w m e z a : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then w else if i=2 then m else if i=3 then e else if i=4 then z else a
def S (M : Model) (D G W T B C F : M.Str) : SEnv M :=
  fun i=>if i=0 then D else if i=1 then G else if i=2 then W else if i=3 then T else if i=4 then B else if i=5 then C else F

def Valid (M : Model) (q w m e z : M.Num) (D G W T B : M.Str) : Prop :=
  Eval M (N M q w m e z z) (S M D G W T B B B) grammar

def Marked (M : Model) (a : M.Num) (F : M.Str) : Prop :=
  M.length F=M.add a M.one ∧ M.bit a F

def TotalProp (M : Model) : Prop :=
  ∃ q w m e z : M.Num, ∃ D G W T B : M.Str,
    Valid M q w m e z D G W T B ∧
      ∀ a F, Marked M a F →
        ∃ C, Eval M (N M q w m e z a) (S M D G W T B C F) bundle

def FailProp (M : Model) : Prop :=
  ∀ q w m e z : M.Num, ∀ D G W T B : M.Str,
    Valid M q w m e z D G W T B →
      ∃ a F C, Marked M a F ∧
        Eval M (N M q w m e z a) (S M D G W T B C F) cyk ∧
        ¬Eval M (N M q w m e z a) (S M D G W T B C F) agrees

def outerN : NSub := fun i=>if i≤4 then .var i else .var 4
def outerS : SSub := fun i=>if i≤4 then i else 4
def innerN : NSub := fun i=>if i≤4 then .var (i+1) else .var 0
def innerS : SSub := fun i=>if i≤4 then i+2 else if i=5 then 0 else 1

def validAt : Formula := subBound outerN outerS grammar
def markedAt : Formula := subBound (fun _=>.var 0) (fun _=>0) marked
def totalAt : Formula := subBound innerN innerS bundle
def failAt : Formula := subBound innerN innerS (.and marked (.and cyk (.not agrees)))

def someNum : Nat → FullFormula → FullFormula
  | 0,p=>p
  | k+1,p=>.someN (someNum k p)
def someStr : Nat → FullFormula → FullFormula
  | 0,p=>p
  | k+1,p=>.someS (someStr k p)
def allNum : Nat → FullFormula → FullFormula
  | 0,p=>p
  | k+1,p=>.allN (allNum k p)
def allStr : Nat → FullFormula → FullFormula
  | 0,p=>p
  | k+1,p=>.allS (allStr k p)

/-- Outer numeric quantifiers bind z,e,m,w,q and strings B,T,W,G,D.
Inner binders are n,F,C. -/
def TotalSentence : FullFormula := someNum 5 (someStr 5
  (.and (.bounded validAt) (.allN (.allS (.implies (.bounded markedAt) (.someS (.bounded totalAt)))))))
def N_total : FullFormula := .not TotalSentence
def N_fail : FullFormula := allNum 5 (allStr 5
  (.implies (.bounded validAt) (.someN (.someS (.someS (.bounded failAt))))))

def onN (M : Model) (q w m e z : M.Num) (n : NEnv M) : NEnv M :=
  push q (push w (push m (push e (push z n))))
def onS (M : Model) (D G W T B : M.Str) (s : SEnv M) : SEnv M :=
  push D (push G (push W (push T (push B s))))

theorem outerN_eq (M : Model) (q w m e z : M.Num) (n : NEnv M) (s : SEnv M) :
    subNEnv M (onN M q w m e z n) s outerN = N M q w m e z z := by
  funext i
  by_cases hi : i≤4
  · have h : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  · have h0 : i≠0 := by omega
    have h1 : i≠1 := by omega
    have h2 : i≠2 := by omega
    have h3 : i≠3 := by omega
    have h4 : i≠4 := by omega
    simp [subNEnv,evalTerm,onN,outerN,N,push,hi,h0,h1,h2,h3,h4]

theorem outerS_eq (M : Model) (D G W T B : M.Str) (s : SEnv M) :
    subSEnv M (onS M D G W T B s) outerS = S M D G W T B B B := by
  funext i
  by_cases hi : i≤4
  · have h : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  · have h0 : i≠0 := by omega
    have h1 : i≠1 := by omega
    have h2 : i≠2 := by omega
    have h3 : i≠3 := by omega
    have h4 : i≠4 := by omega
    simp [subSEnv,onS,outerS,S,push,hi,h0,h1,h2,h3,h4,Function.comp_def]

theorem innerN_eq (M : Model) (q w m e z a : M.Num) (n : NEnv M) (s : SEnv M) :
    subNEnv M (push a (onN M q w m e z n)) s innerN = N M q w m e z a := by
  funext i
  by_cases hi : i≤4
  · have h : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  · have h0 : i≠0 := by omega
    have h1 : i≠1 := by omega
    have h2 : i≠2 := by omega
    have h3 : i≠3 := by omega
    have h4 : i≠4 := by omega
    simp [subNEnv,evalTerm,onN,innerN,N,push,hi,h0,h1,h2,h3,h4]

theorem innerS_eq (M : Model) (D G W T B C F : M.Str) (s : SEnv M) :
    subSEnv M (push C (push F (onS M D G W T B s))) innerS = S M D G W T B C F := by
  funext i
  by_cases hi : i≤5
  · have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · have h0 : i≠0 := by omega
    have h1 : i≠1 := by omega
    have h2 : i≠2 := by omega
    have h3 : i≠3 := by omega
    have h4 : i≠4 := by omega
    have h5 : i≠5 := by omega
    have hi4 : ¬i≤4 := by omega
    simp [subSEnv,onS,innerS,S,push,hi4,h0,h1,h2,h3,h4,h5,Function.comp_def]

theorem validAt_eval (M : Model) (q w m e z : M.Num) (D G W T B : M.Str)
    (n : NEnv M) (s : SEnv M) :
    Eval M (onN M q w m e z n) (onS M D G W T B s) validAt ↔
      Valid M q w m e z D G W T B := by
  rw [validAt,eval_subBound,outerN_eq,outerS_eq]; rfl

theorem totalAt_eval (M : Model) (q w m e z a : M.Num) (D G W T B C F : M.Str)
    (n : NEnv M) (s : SEnv M) :
    Eval M (push a (onN M q w m e z n)) (push C (push F (onS M D G W T B s))) totalAt ↔
      Eval M (N M q w m e z a) (S M D G W T B C F) bundle := by
  rw [totalAt,eval_subBound,innerN_eq,innerS_eq]

theorem marker_eval (M : Model) (q w m e z a : M.Num) (D G W T B F : M.Str)
    (n : NEnv M) (s : SEnv M) :
    Eval M (push a (onN M q w m e z n)) (push F (onS M D G W T B s)) markedAt ↔
      Marked M a F := by rfl

theorem failAt_eval (M : Model) (q w m e z a : M.Num) (D G W T B C F : M.Str)
    (n : NEnv M) (s : SEnv M) :
    Eval M (push a (onN M q w m e z n)) (push C (push F (onS M D G W T B s))) failAt ↔
      Marked M a F ∧ Eval M (N M q w m e z a) (S M D G W T B C F) cyk ∧
        ¬Eval M (N M q w m e z a) (S M D G W T B C F) agrees := by
  rw [failAt,eval_subBound,innerN_eq,innerS_eq]; rfl

theorem totalSentence_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s TotalSentence ↔ TotalProp M := by
  change (∃ z e m w q : M.Num,∃ B T W G D : M.Str,
    Eval M (onN M q w m e z n) (onS M D G W T B s) validAt ∧
      ∀ a F, Eval M (push a (onN M q w m e z n)) (push F (onS M D G W T B s)) markedAt →
      ∃ C, Eval M (push a (onN M q w m e z n)) (push C (push F (onS M D G W T B s))) totalAt) ↔ _
  simp only [validAt_eval,marker_eval,totalAt_eval]
  constructor
  · rintro ⟨z,e,m,w,q,B,T,W,G,D,h⟩
    exact ⟨q,w,m,e,z,D,G,W,T,B,h⟩
  · rintro ⟨q,w,m,e,z,D,G,W,T,B,h⟩
    exact ⟨z,e,m,w,q,B,T,W,G,D,h⟩

theorem N_total_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s N_total ↔ ¬TotalProp M := by
  simp only [N_total,Holds,totalSentence_semantics]

theorem N_fail_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s N_fail ↔ FailProp M := by
  change (∀ z e m w q : M.Num,∀ B T W G D : M.Str,
    Eval M (onN M q w m e z n) (onS M D G W T B s) validAt →
      ∃ a F C,Eval M (push a (onN M q w m e z n))
        (push C (push F (onS M D G W T B s))) failAt) ↔ _
  simp only [validAt_eval,failAt_eval]
  constructor
  · intro h q w m e z D G W T B hv
    exact h z e m w q B T W G D hv
  · intro h z e m w q B T W G D hv
    exact h q w m e z D G W T B hv

theorem grammar_invariant (M : Model) (q w m e z a : M.Num) (D G W T B C F : M.Str) :
    Eval M (N M q w m e z a) (S M D G W T B C F) grammar ↔
      Valid M q w m e z D G W T B := by
  unfold Valid
  simp only [grammar,Eval,eval_subBound]
  have hn : subNEnv M (N M q w m e z a) (S M D G W T B C F) gramN =
      subNEnv M (N M q w m e z z) (S M D G W T B B B) gramN := by
    funext i
    by_cases hi : i≤3
    · have h : i=0∨i=1∨i=2∨i=3 := by omega
      rcases h with rfl|rfl|rfl|rfl <;> rfl
    · simp [subNEnv,gramN,hi,evalTerm,N]
  have hn' : subNEnv M (N M q w m e z a) (S M D G W T B C F) projN =
      subNEnv M (N M q w m e z z) (S M D G W T B B B) projN := by
    funext i
    by_cases hi : i≤1
    · have h : i=0∨i=1 := by omega
      rcases h with rfl|rfl <;> rfl
    · simp [subNEnv,projN,hi,evalTerm,N]
  have hs : subSEnv M (S M D G W T B C F) gramS =
      subSEnv M (S M D G W T B B B) gramS := by
    funext i
    by_cases hi : i≤1
    · have h : i=0∨i=1 := by omega
      rcases h with rfl|rfl <;> rfl
    · simp [subSEnv,gramS,hi,S,Function.comp_def]
  have hs' : subSEnv M (S M D G W T B C F) projS =
      subSEnv M (S M D G W T B B B) projS := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      simp [subSEnv,projS,S,h0,h1,h2,Function.comp_def]
  rw [hn,hn',hs,hs']

theorem std_eval (p : Formula) (q w m e z a : stdCanonical.Num)
    (D G W T B C F : stdCanonical.Str) :
    Eval stdCanonical (N stdCanonical q w m e z a) (S stdCanonical D G W T B C F) p ↔
      Eval stdModel (nEnv q w m e z a) (sEnv D.val G.val W.val T.val B.val C.val F.val) p := by
  rw [std_absoluteness]
  have hn : stdInclusion.nImage (N stdCanonical q w m e z a)=nEnv q w m e z a := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
      simp [InitialEmbedding.nImage,stdInclusion,N,nEnv,h0,h1,h2,h3,h4]
  have hs : stdInclusion.sImage (S stdCanonical D G W T B C F)=
      sEnv D.val G.val W.val T.val B.val C.val F.val := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;>
      simp [InitialEmbedding.sImage,stdInclusion,S,sEnv,h0,h1,h2,h3,h4,h5]
  rw [hn,hs]

theorem std_total_false : ¬TotalProp stdCanonical := by
  rintro ⟨q,w,m,e,z,D,G,W,T,B,hvalid,htotal⟩
  let empty : stdCanonical.Str := ⟨[],Or.inl rfl⟩
  have hg := (grammar_invariant stdCanonical q w m e z stdCanonical.zero D G W T B empty empty).mpr hvalid
  have hg' := (std_eval grammar q w m e z stdCanonical.zero D G W T B empty empty).mp hg
  obtain ⟨a,F,hF,hl,hm,hbad⟩ :=
    standard_bundle_failure q w m e z D.val G.val W.val T.val B.val hg'
  let F' : stdCanonical.Str := ⟨F,hF⟩
  obtain ⟨C,hC⟩ := htotal a F' ⟨hl,hm⟩
  exact hbad C.val ((std_eval bundle q w m e z a D G W T B C F').mp hC)

noncomputable def emptyMarked : canonicalCut.Str :=
  ⟨ofStrings (fun _ => [true]),(canonS_rep _).mpr
    (Filter.Eventually.of_forall fun _ => Or.inr rfl),std_poly 1⟩

theorem cut_valid : Valid canonicalCut qCut wCut mCut eCut zCut
    dCut ATG.GrammarCut.literalGrammar wCertCut tCut bCut := by
  obtain ⟨C,hC⟩ := cut_bundle_total eCut emptyMarked (fun _=>0) (fun _=>[true]) rfl rfl
    (Filter.Eventually.of_forall fun _=>⟨rfl,rfl⟩)
  have h : Eval canonicalCut (cutN eCut) (cutS C emptyMarked) grammar := hC.1
  exact (grammar_invariant canonicalCut qCut wCut mCut eCut zCut eCut
    dCut ATG.GrammarCut.literalGrammar wCertCut tCut bCut C emptyMarked).mp h

theorem cut_total_true : TotalProp canonicalCut := by
  refine ⟨qCut,wCut,mCut,eCut,zCut,dCut,ATG.GrammarCut.literalGrammar,wCertCut,tCut,bCut,
    cut_valid,?_⟩
  intro a F hm
  exact cut_bundle_total_internal a F hm

theorem N_total_TV0_independent :
    ¬Provable TV0Axiom N_total ∧ ¬Provable TV0Axiom (.not N_total) := by
  constructor
  · exact countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>eCut)
      (fun _=>emptyMarked) (fun h=>(N_total_semantics _ _ _).mp h cut_total_true)
  · exact countermodel_nonproof stdCanonical std_satisfies_TV0 (fun _=>stdCanonical.zero)
      (fun _=>⟨[],Or.inl rfl⟩) (fun h=>h ((N_total_semantics _ _ _).mpr std_total_false))

theorem N_total_V0_independent :
    ¬Provable V0.Axiom N_total ∧ ¬Provable V0.Axiom (.not N_total) := by
  constructor
  · exact countermodel_nonproof canonicalCut canonicalCut_satisfies_V0 (fun _=>eCut)
      (fun _=>emptyMarked) (fun h=>(N_total_semantics _ _ _).mp h cut_total_true)
  · exact countermodel_nonproof stdCanonical std_satisfies_V0 (fun _=>stdCanonical.zero)
      (fun _=>⟨[],Or.inl rfl⟩) (fun h=>h ((N_total_semantics _ _ _).mpr std_total_false))

#print axioms grammar_invariant
#print axioms std_eval
#print axioms std_total_false
#print axioms cut_valid
#print axioms cut_total_true
#print axioms N_total_TV0_independent
#print axioms N_total_V0_independent
#print axioms outerN_eq
#print axioms outerS_eq
#print axioms innerN_eq
#print axioms innerS_eq
#print axioms validAt_eval
#print axioms totalAt_eval
#print axioms marker_eval
#print axioms failAt_eval
#print axioms totalSentence_semantics
#print axioms N_total_semantics
#print axioms N_fail_semantics
end ATG.GrammarClosed
