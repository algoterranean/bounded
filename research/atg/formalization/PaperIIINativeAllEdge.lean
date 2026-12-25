import PaperIIINativeFieldFormula

namespace ATGPaperIIINativeAllEdge
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIMCVPDNF ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIINativeSelectorEdge ATGPaperIIINativeStateOr ATGPaperIIINativePlan
open ATGPaperIIINativePlanFormula ATGPaperIIINativeFieldFormula
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

def staticArgs (q n T i : E) (S : SelectorE) : Nat→E :=
  fun j=>if j=0 then q else if j=1 then n else if j=2 then T else if j=3 then i
    else if j=4 then S.c else if j=5 then S.h else if j=6 then S.h0 else if j=7 then S.h1
    else if j=8 then S.l else if j=9 then S.a else if j=10 then S.d0 else S.d1

def staticAt (q n T i : E) (S : SelectorE) : P := fun d=>
  subBound (fun j=>staticArgs q n T i S j d) id staticFormula

theorem staticAt_sem (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat)
    (q raw T i : E) (S : SelectorE) :
    Eval M n s (staticAt q raw T i S d) ↔
      StaticSelected M (evalTerm M n s (q d)) (evalTerm M n s (raw d))
        (evalTerm M n s (T d)) (evalTerm M n s (i d)) (s 0) (selectorEVal M n s d S) := by
  unfold staticAt
  rw [eval_subBound]
  have he : subNEnv M n s (fun j=>staticArgs q raw T i S j d)=
      staticEnv (evalTerm M n s (q d)) (evalTerm M n s (raw d)) (evalTerm M n s (T d))
        (evalTerm M n s (i d)) (selectorEVal M n s d S) := by
    funext j
    simp only [subNEnv,staticArgs,staticEnv,selectorEVal]
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rfl
  rw [he]
  exact staticFormula_sem M _ _ _ _ _ s

def fieldArgs (q n T y p extra : E) (S : SelectorE) (P : PlanE) : Nat→E :=
  fun j=>if j=0 then q else if j=1 then n else if j=2 then T else if j=3 then y
    else if j=4 then p else if j=5 then extra else if j=6 then S.h0 else if j=7 then S.h1
    else if j=8 then S.l else if j=9 then P.rule.dest else if j=10 then P.rule.w0 else if j=11 then P.rule.w1
    else if j=12 then P.rule.emit else if j=13 then P.h else if j=14 then P.h0
    else if j=15 then P.h1 else P.l

def fieldAt (q n T y p extra : E) (S : SelectorE) (P : PlanE) : PaperI.NativeFormula.P := fun d=>
  subBound (fun j=>fieldArgs q n T y p extra S P j d) id fieldFormula

theorem fieldAt_sem (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat)
    (q raw T y p extra : E) (S : SelectorE) (P : PlanE) :
    Eval M n s (fieldAt q raw T y p extra S P d) ↔
      FieldPlan M (evalTerm M n s (q d)) (evalTerm M n s (raw d))
        (evalTerm M n s (T d)) (evalTerm M n s (y d)) (evalTerm M n s (p d))
        (evalTerm M n s (extra d)) (selectorEVal M n s d S) (planEVal M n s d P) := by
  unfold fieldAt
  rw [eval_subBound]
  have he : subNEnv M n s (fun j=>fieldArgs q raw T y p extra S P j d)=
      fieldEnv (evalTerm M n s (q d)) (evalTerm M n s (raw d)) (evalTerm M n s (T d))
        (evalTerm M n s (y d)) (evalTerm M n s (p d)) (evalTerm M n s (extra d))
        (selectorEVal M n s d S) (planEVal M n s d P) := by
    funext j
    simp only [subNEnv,fieldArgs,fieldEnv,selectorEVal,planEVal,ruleEVal]
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    rfl
  rw [he]
  exact fieldFormula_sem M _ _ _ _ _ _ _ _ s

/-- The complete OR-edge formula for all original physical row fields.
    Its numeric existential plan carries actual code actions and next
    head/length positions, not a fabricated next row. -/
def nativeAllOr (C : Code) : Formula :=
  let z:=free 0
  let u:=free 1
  let x:=free 2
  let g:=free 3
  let q:=free 5
  let n:=free 6
  let T:=free 7
  let B:=free 8
  (existsN B fun c=>existsN B fun h=>existsN B fun h0=>existsN B fun h1=>
    existsN B fun l=>existsN B fun a=>existsN B fun d0=>existsN B fun d1=>
    existsN (succ q) fun d=>existsN (numeral 2) fun w0=>existsN (numeral 2) fun w1=>
    existsN (numeral 2) fun ia=>existsN (numeral 2) fun m0=>existsN (numeral 2) fun m1=>
    existsN (numeral 2) fun em=>existsN (succ n) fun H=>existsN (succ z) fun H0=>
    existsN (succ z) fun H1=>existsN (succ z) fun L=>existsN g fun y=>existsN one fun p=>
    existsN g fun extra=>
      let S : SelectorE := ⟨c,h,h0,h1,l,a,d0,d1⟩
      let plan : PlanE := ⟨⟨d,w0,w1,ia,m0,m1,em⟩,H,H0,H1,L⟩
      and (eq u (pairE (selectorKey c h h0 h1 l a d0 d1) extra))
        (and (eq x (pairE y p)) (and (staticAt q n T z S)
          (and (planTerm C n S plan) (fieldAt q n T y p extra S plan))))) 0

def ModelPlanBounds (M : Model) (q n i : M.Num) (P : Plan M) : Prop :=
  M.le P.rule.dest (suc M q) ∧ M.le P.rule.w0 (nv M 2) ∧ M.le P.rule.w1 (nv M 2) ∧
    M.le P.rule.inAct (nv M 2) ∧ M.le P.rule.mv0 (nv M 2) ∧ M.le P.rule.mv1 (nv M 2) ∧ M.le P.rule.emit (nv M 2) ∧
    M.le P.h (suc M n) ∧ M.le P.h0 (suc M i) ∧ M.le P.h1 (suc M i) ∧ M.le P.l (suc M i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem nativeAllOr_sem (M : Model) (C : Code) (n : NEnv M) (s : SEnv M) (z u x : M.Num) :
    Edge M (nativeAllOr C) n s z u x ↔
    ∃ S : Selector M,SelectorBound M (n 5) S ∧
      ∃ P,ModelPlanBounds M (n 2) (n 3) z P ∧
      ∃ y,M.le y (n 0) ∧ ∃ p,M.le p M.one ∧ ∃ extra,M.le extra (n 0) ∧
      u=clauseKey M S extra ∧ x=literalKey M y p ∧
      StaticSelected M (n 2) (n 3) (n 4) z (s 0) S ∧ PlanFor M C (n 3) S P ∧
      FieldPlan M (n 2) (n 3) (n 4) y p extra S P := by
  simp only [Edge,nativeAllOr,existsN,PaperI.NativeFormula.and,eq,zero,one,succ,free,Eval,evalTerm,
    selectorKey,pairE,pairT_model,push,evalNatTerm_generic,staticAt_sem,planTerm_sem,fieldAt_sem,
    selectorEVal,planEVal,ruleEVal]
  constructor
  · rintro ⟨c,hc,h,hh,h0,hh0,h1,hh1,l,hl,a,ha,d0,hd0,d1,hd1,d,hd,w0,hw0,w1,hw1,ia,hia,m0,hm0,m1,hm1,em,hem,
      H,hH,H0,hH0,H1,hH1,L,hL,y,hy,p,hp,extra,he,hu,hx,hs,hplan,hfield⟩
    exact ⟨⟨c,h,h0,h1,l,a,d0,d1⟩,⟨hc,hh,hh0,hh1,hl,ha,hd0,hd1⟩,
      ⟨⟨d,w0,w1,ia,m0,m1,em⟩,H,H0,H1,L⟩,⟨hd,hw0,hw1,hia,hm0,hm1,hem,hH,hH0,hH1,hL⟩,
      y,hy,p,hp,extra,he,hu,hx,hs,hplan,hfield⟩
  · rintro ⟨⟨c,h,h0,h1,l,a,d0,d1⟩,⟨hc,hh,hh0,hh1,hl,ha,hd0,hd1⟩,
      ⟨⟨d,w0,w1,ia,m0,m1,em⟩,H,H0,H1,L⟩,⟨hd,hw0,hw1,hia,hm0,hm1,hem,hH,hH0,hH1,hL⟩,
      y,hy,p,hp,extra,he,hu,hx,hs,hplan,hfield⟩
    exact ⟨c,hc,h,hh,h0,hh0,h1,hh1,l,hl,a,ha,d0,hd0,d1,hd1,d,hd,w0,hw0,w1,hw1,ia,hia,m0,hm0,m1,hm1,em,hem,
      H,hH,H0,hH0,H1,hH1,L,hL,y,hy,p,hp,extra,he,hu,hx,hs,hplan,hfield⟩

end ATGPaperIIINativeAllEdge
#print axioms ATGPaperIIINativeAllEdge.staticAt_sem
#print axioms ATGPaperIIINativeAllEdge.fieldAt_sem
#print axioms ATGPaperIIINativeAllEdge.nativeAllOr_sem
