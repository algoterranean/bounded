import PaperIIINativePlan

namespace ATGPaperIIINativePlanFormula
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIINativeStateOr ATGPaperIIINativePlan
set_option linter.unusedSimpArgs false

structure RuleE where
  dest : E
  w0 : E
  w1 : E
  inAct : E
  mv0 : E
  mv1 : E
  emit : E

def ruleEVal (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (R : RuleE) : RuleOut M :=
  ⟨evalTerm M n s (R.dest d),evalTerm M n s (R.w0 d),evalTerm M n s (R.w1 d),
    evalTerm M n s (R.inAct d),evalTerm M n s (R.mv0 d),evalTerm M n s (R.mv1 d),
    evalTerm M n s (R.emit d)⟩

def rowEq (R : RuleE) (row : Row) : P :=
  and (eq R.dest (numeral row.dest))
    (and (eq R.w0 (numeral (row.actions.getD 0 0)))
      (and (eq R.w1 (numeral (row.actions.getD 1 0)))
        (and (eq R.inAct (numeral (row.actions.getD 2 0)))
          (and (eq R.mv0 (numeral (row.actions.getD 3 0)))
            (and (eq R.mv1 (numeral (row.actions.getD 4 0)))
              (eq R.emit (numeral (row.actions.getD 5 0))))))))

theorem rowEq_sem (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (R : RuleE) (row : Row) :
    Eval M n s (rowEq R row d) ↔ ruleEVal M n s d R=rowOut M row := by
  simp only [rowEq,PaperI.NativeFormula.and,eq,numeral,Eval,evalNatTerm_generic,ruleEVal,rowOut,RuleOut.mk.injEq]
  rfl

def ruleTable (C : Code) (r : E) (R : RuleE) : P :=
  (List.range C.rows.length).foldr
    (fun k p=>or (and (eq r (numeral k)) (rowEq R (C.rows.getD k (defaultRow C.q)))) p)
    (fun _=>.falsum)

theorem ruleTable_sem (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (C : Code) (r : E) (R : RuleE) :
    Eval M n s (ruleTable C r R d) ↔ ∃ k<C.rows.length,evalTerm M n s (r d)=nv M k ∧
      ruleEVal M n s d R=rowOut M (C.rows.getD k (defaultRow C.q)) := by
  unfold ruleTable
  have H (L : List Nat) :
      Eval M n s ((L.foldr (fun k p=>or (and (eq r (numeral k)) (rowEq R (C.rows.getD k (defaultRow C.q)))) p)
        (fun _=>.falsum)) d) ↔ ∃ k∈L,evalTerm M n s (r d)=nv M k ∧
          ruleEVal M n s d R=rowOut M (C.rows.getD k (defaultRow C.q)) := by
    induction L with
    | nil => simp [Eval]
    | cons k ks ih =>
      simp only [List.foldr_cons,PaperI.NativeFormula.and,PaperI.NativeFormula.or,eq,numeral,Eval,evalNatTerm_generic]
      rw [rowEq_sem,ih]
      simp [List.mem_cons,or_and_right,exists_or]
      rfl
  simpa only [List.mem_range] using H (List.range C.rows.length)

def frozenEq (c d0 d1 : E) (R : RuleE) : P :=
  and (eq R.dest c)
    (and (eq R.w0 d0) (and (eq R.w1 d1)
      (and (eq R.inAct one) (and (eq R.mv0 one) (and (eq R.mv1 one) (eq R.emit zero))))))

def ruleTerm (C : Code) (c a d0 d1 : E) (R : RuleE) : P :=
  or (and (lt c (numeral C.q)) (ruleTable C (scanIndex c a d0 d1) R))
    (and (le (numeral C.q) c) (frozenEq c d0 d1 R))

def emitTerm (old new a : E) : P :=
  or (and (eq a zero) (eq new old))
    (and (PaperI.NativeFormula.not (eq a zero)) (eq new (succ old)))

structure SelectorE where
  c : E
  h : E
  h0 : E
  h1 : E
  l : E
  a : E
  d0 : E
  d1 : E

def selectorEVal (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (S : SelectorE) : Selector M :=
  ⟨evalTerm M n s (S.c d),evalTerm M n s (S.h d),evalTerm M n s (S.h0 d),evalTerm M n s (S.h1 d),
    evalTerm M n s (S.l d),evalTerm M n s (S.a d),evalTerm M n s (S.d0 d),evalTerm M n s (S.d1 d)⟩

structure PlanE where
  rule : RuleE
  h : E
  h0 : E
  h1 : E
  l : E

def planEVal (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (P : PlanE) : Plan M :=
  ⟨ruleEVal M n s d P.rule,evalTerm M n s (P.h d),evalTerm M n s (P.h0 d),
    evalTerm M n s (P.h1 d),evalTerm M n s (P.l d)⟩

theorem ruleTerm_sem (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (C : Code) (S : SelectorE) (R : RuleE) :
    Eval M n s (ruleTerm C S.c S.a S.d0 S.d1 R d) ↔
      RuleFor M C (selectorEVal M n s d S) (ruleEVal M n s d R) := by
  simp only [ruleTerm,PaperI.NativeFormula.and,PaperI.NativeFormula.or,lt,le,eq,numeral,Eval,
    evalNatTerm_generic,RuleFor,selectorEVal]
  rw [ruleTable_sem]
  simp only [scanRowM,scanIndex,add,mul,numeral,evalTerm,evalNatTerm_generic,frozenEq,PaperI.NativeFormula.and,
    eq,one,zero,Eval,ruleEVal,frozenOut,RuleOut.mk.injEq]
  rfl

def planTerm (C : Code) (n : E) (S : SelectorE) (P : PlanE) : PaperI.NativeFormula.P :=
  and (ruleTerm C S.c S.a S.d0 S.d1 P.rule)
    (and (inputMoveRelation S.h P.h P.rule.inAct (succ n))
      (and (moveRelation S.h0 P.h0 P.rule.mv0) (and (moveRelation S.h1 P.h1 P.rule.mv1)
        (emitTerm S.l P.l P.rule.emit))))

theorem planTerm_sem (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat)
    (C : Code) (raw : E) (S : SelectorE) (P : PlanE) :
    Eval M n s (planTerm C raw S P d) ↔
      PlanFor M C (evalTerm M n s (raw d)) (selectorEVal M n s d S) (planEVal M n s d P) := by
  simp only [planTerm,PaperI.NativeFormula.and,Eval,PlanFor,planEVal]
  rw [ruleTerm_sem]
  simp only [inputMoveRelation,moveRelation,leftMove,emitTerm,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,eq,lt,zero,one,succ,add,numeral,Eval,evalTerm,evalNatTerm_generic,
    inputMoveM,Move,Emit,selectorEVal,ruleEVal,suc]
  rfl

end ATGPaperIIINativePlanFormula
#print axioms ATGPaperIIINativePlanFormula.rowEq_sem
#print axioms ATGPaperIIINativePlanFormula.ruleTable_sem
#print axioms ATGPaperIIINativePlanFormula.ruleTerm_sem
#print axioms ATGPaperIIINativePlanFormula.planTerm_sem
