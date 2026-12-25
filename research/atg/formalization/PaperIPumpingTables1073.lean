import PaperIPumpingSpan1073

/-! Literal old-language comprehension of both exact doubling-rule
projection arrays, with global soundness even outside declared ranges.
Physical grammar bytes and field certificate are separate dependencies. -/
namespace ATG.PaperIPumpingTables1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073
open ATG.GuardedResourcePrograms ATGPaperIIIModEntail ATGPaperIIIV0Arith
open ATGPaperIIICNBarePow

def termRule (M : Model) (a t : M.Num) : Prop :=
  (a=M.zero∨a=M.one) ∧ t=M.zero

def binRule (M : Model) (J a b c : M.Num) : Prop :=
  b=c ∧ b≠M.zero ∧ M.le b J ∧ (a=M.zero∨(a=suc M b ∧ M.le a J))

def termSelector : Formula :=
  (ex (free 1) fun a=>conj [eq (free 0) (pair a (lit 0)),or (eq a (lit 0)) (eq a (lit 1))]) 0

def binSelector : Formula :=
  (ex (free 1) fun a=>ex (free 1) fun b=>
    conj [eq (free 0) (idxE a b b),neg (eq b (lit 0)),
      or (eq a (lit 0)) (eq a (add b (lit 1)))]) 0

theorem termSelector_eval (M : Model) (HV : Satisfies M V0.Axiom) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss termSelector ↔
      ∃ a,M.le a (ns 1) ∧ ns 0=pairM M a M.zero ∧ (a=M.zero∨a=M.one) := by
  let A:=basic_facts M HV ss
  have h1:=nv_one A HV ss
  simp only [termSelector,ex,conj,eq,pair,lit,free,GrammarParseFormula.and,GrammarParseFormula.or,
    Eval,pairT_model,numVal_eq,evalTerm,push,h1,show nv M 0=M.zero from rfl,and_true,Nat.zero_add]

theorem binSelector_eval (M : Model) (HV : Satisfies M V0.Axiom) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss binSelector ↔
      ∃ a,M.le a (ns 1) ∧ ∃ b,M.le b (ns 1) ∧
        ns 0=idxM M a b b ∧ b≠M.zero ∧ (a=M.zero∨a=suc M b) := by
  let A:=basic_facts M HV ss
  have h1:=nv_one A HV ss
  simp only [binSelector,ex,conj,eq,pair,lit,free,idxE,neg,add,GrammarParseFormula.and,GrammarParseFormula.or,
    Eval,pairT_model,numVal_eq,evalTerm,push,h1,show nv M 0=M.zero from rfl,and_true,Nat.zero_add,idxM,suc]

theorem rule_tables_create (M : Model) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
    (J : M.Num) (hJ : M.le M.one J) :
    ∃ T B : M.Str,
      (∀ a t,M.bit (pairM M a t) T↔termRule M a t) ∧
      (∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c) := by
  let A:=basic_facts M HV ss
  let kt:=pairM M J M.zero
  let kb:=idxM M J J J
  obtain ⟨T,hT,ht⟩ := comprehension_of_satisfies M HV termSelector (fun _=>J) ss (suc M kt)
  obtain ⟨B,hB,hb⟩ := comprehension_of_satisfies M HV binSelector (fun _=>J) ss (suc M kb)
  refine ⟨T,B,?_,?_⟩
  · intro a t
    constructor
    · intro h
      have hlt := strict_le_trans A HV ss _ _ _ (A.L1 _ _ h) hT
      obtain ⟨v,hv,he,hr⟩ := (termSelector_eval M HV _ ss).mp ((ht _ hlt).mp h)
      obtain ⟨h1,h2⟩ := pairM_injective A HV ss _ _ _ _ he
      exact ⟨h1.symm ▸ hr,h2⟩
    · rintro ⟨ha,rfl⟩
      have haJ : M.le a J := by rcases ha with rfl|rfl; exact A.B9 _; exact hJ
      have hd : M.le (pairM M a M.zero) kt := pairM_mono A HV ss _ _ _ _ haJ (le_refl A _)
      apply (ht _ ((A.B11 _ _).mp hd)).mpr
      exact (termSelector_eval M HV _ ss).mpr ⟨a,haJ,rfl,ha⟩
  · intro a b c
    constructor
    · intro h
      have hlt := strict_le_trans A HV ss _ _ _ (A.L1 _ _ h) hB
      obtain ⟨v,hv,u,hu,he,hNZ,hR⟩ := (binSelector_eval M HV _ ss).mp ((hb _ hlt).mp h)
      obtain ⟨h1,h2⟩ := pairM_injective A HV ss _ _ _ _ he
      obtain ⟨h3,h4⟩ := pairM_injective A HV ss _ _ _ _ h1
      subst v; subst u; subst c
      exact ⟨rfl,hNZ,hu,hR.imp id (fun h=>⟨h,hv⟩)⟩
    · rintro ⟨rfl,hNZ,hbJ,ha⟩
      have haJ : M.le a J := by rcases ha with rfl|h; exact A.B9 _; exact h.2
      have he : M.le (idxM M a b b) kb :=
        pairM_mono A HV ss _ _ _ _ (pairM_mono A HV ss _ _ _ _ haJ hbJ) hbJ
      apply (hb _ ((A.B11 _ _).mp he)).mpr
      exact (binSelector_eval M HV _ ss).mpr ⟨a,haJ,b,hbJ,rfl,hNZ,ha.imp id And.left⟩

theorem rule_tables_doubling (M : Model) (J : M.Num) (T B : M.Str)
    (HT : ∀ a t,M.bit (pairM M a t) T↔termRule M a t)
    (HB : ∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c) :
    DoublingTables M T B :=
  ⟨fun a t _ h=>(HT a t).mp h |>.1,
    fun a b c h=>let v:=(HB a b c).mp h; ⟨v.1,v.2.1,v.2.2.2.imp id And.left⟩⟩

#print axioms termSelector_eval
#print axioms binSelector_eval
#print axioms rule_tables_create
#print axioms rule_tables_doubling
end ATG.PaperIPumpingTables1073
