import PaperIIActualOldLanguageReduct1068

/-! Truth-preserving literal old-language translation into formed CN
syntax with an exact old-language reduct; quantifier shifts are checked
on the two independently indexed variable environments. -/
set_option maxHeartbeats 800000
namespace ATG.PaperII.ActualOldLanguageReduct1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVCodedSubstitution
noncomputable section

def wk {k:Nat}{ctx:Fin k→Ty}{t:Ty}(s:Ty)(a:CTerm k ctx t):CTerm (k+1) (PushCtx s ctx) t:=
  ctsubst (cweakSub s) a

def liftN {k:Nat}{ctx:Fin k→Ty}(n:NT ctx):NT (PushCtx .num ctx)
  | 0=>.var 0
  | j+1=>wk .num (n j)
def liftS {k:Nat}{ctx:Fin k→Ty}(s:ST ctx):ST (PushCtx .str ctx)
  | 0=>.var 0
  | j+1=>wk .str (s j)

theorem wk_exact (M:Interp){k:Nat}{ctx:Fin k→Ty}{s t:Ty}
    (x:IEnv M ctx)(v:M.carrier s)(a:CTerm k ctx t):
    ev M (push M s v x) (realizeTerm (wk s a))=ev M x (realizeTerm a):=by
  rw [wk,realize_ctsubst]
  exact ev_weak M x v (realizeTerm a)

theorem liftN_exact (M:Interp){k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(v:M.carrier .num)(n:NT ctx):
    nEnv M (push M .num v x) (liftN n)=ATG.TwoSorted.push v (nEnv M x n):=by
  funext j
  cases j with
  | zero=>rfl
  | succ j=>exact wk_exact M x v (n j)

theorem liftS_exact (M:Interp){k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(v:M.carrier .str)(s:ST ctx):
    sEnv M (push M .str v x) (liftS s)=ATG.TwoSorted.push v (sEnv M x s):=by
  funext j
  cases j with
  | zero=>rfl
  | succ j=>exact wk_exact M x v (s j)

theorem unchangedN (M:Interp){k:Nat}{ctx:Fin k→Ty}{s:Ty}(x:IEnv M ctx)(v:M.carrier s)(n:NT ctx):
    nEnv M (push M s v x) (fun j=>wk s (n j))=nEnv M x n:=by
  funext j;exact wk_exact M x v (n j)
theorem unchangedS (M:Interp){k:Nat}{ctx:Fin k→Ty}{s:Ty}(x:IEnv M ctx)(v:M.carrier s)(ss:ST ctx):
    sEnv M (push M s v x) (fun j=>wk s (ss j))=sEnv M x ss:=by
  funext j;exact wk_exact M x v (ss j)

def bounded {k:Nat}{ctx:Fin k→Ty}(n:NT ctx)(s:ST ctx):ATG.TwoSorted.Formula→CNFormula ctx
  | .falsum=>.bot
  | .truth=>.top
  | .eq a b=>.equal (numTerm n s a) (numTerm n s b)
  | .strEq i j=>.equal (s i) (s j)
  | .le a b=>.le (numTerm n s a) (numTerm n s b)
  | .bit a j=>.bit (numTerm n s a) (s j)
  | .not p=>.neg (bounded n s p)
  | .and p q=>.and (bounded n s p) (bounded n s q)
  | .or p q=>.or (bounded n s p) (bounded n s q)
  | .implies p q=>implication (bounded n s p) (bounded n s q)
  | .allLE t p=>.all .num (implication (.le (.var 0) (wk .num (numTerm n s t)))
        (bounded (liftN n) (fun j=>wk .num (s j)) p))
  | .someLE t p=>.ex .num (.and (.le (.var 0) (wk .num (numTerm n s t)))
        (bounded (liftN n) (fun j=>wk .num (s j)) p))

theorem bounded_exact (M:Interp)(p:ATG.TwoSorted.Formula):
    ∀ {k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(n:NT ctx)(s:ST ctx),
      cnSat M x (bounded n s p)↔ATG.TwoSorted.Eval (reduct M) (nEnv M x n) (sEnv M x s) p:=by
  induction p with
  | falsum=>intros;rfl
  | truth=>intros;change (False→False) ↔ True;tauto
  | eq a b=>intros;simp only [bounded,cn_equal,ATG.TwoSorted.Eval,numTerm_exact]
  | strEq i j=>intros;rfl
  | le a b=>intros;simp only [bounded,le_exact,ATG.TwoSorted.Eval,numTerm_exact]
  | bit a j=>intros;simp only [bounded,bit_exact,ATG.TwoSorted.Eval,numTerm_exact,sEnv]
  | not p hp=>intros;simp only [bounded,cn_neg,ATG.TwoSorted.Eval,hp]
  | and p q hp hq=>intros;simp only [bounded,cn_and,ATG.TwoSorted.Eval,hp,hq]
  | or p q hp hq=>intros;simp only [bounded,cn_or,ATG.TwoSorted.Eval,hp,hq]
  | implies p q hp hq=>
    intros
    simp only [bounded,implication,cn_or,cn_neg,ATG.TwoSorted.Eval,hp,hq]
    tauto
  | allLE t p hp=>
    intro k ctx x n s
    simp only [bounded,cn_all,implication,cn_or,cn_neg,le_exact,ATG.TwoSorted.Eval,
      wk_exact,numTerm_exact,hp,liftN_exact,unchangedS]
    change (∀ v,¬(reduct M).le v _ ∨ _)↔_
    constructor
    · intro h v hv;exact (h v).resolve_left (fun hn=>hn hv)
    · intro h v;by_cases hv:(reduct M).le v (ATG.TwoSorted.evalTerm (reduct M) (nEnv M x n) (sEnv M x s) t);exact Or.inr (h v hv);exact Or.inl hv
  | someLE t p hp=>
    intro k ctx x n s
    simp only [bounded,cn_ex,cn_and,le_exact,ATG.TwoSorted.Eval,wk_exact,numTerm_exact,hp,liftN_exact,unchangedS]
    rfl

def full {k:Nat}{ctx:Fin k→Ty}(n:NT ctx)(s:ST ctx):ATG.TwoSorted.FullFormula→CNFormula ctx
  | .bounded p=>bounded n s p
  | .falsum=>.bot
  | .truth=>.top
  | .and p q=>.and (full n s p) (full n s q)
  | .or p q=>.or (full n s p) (full n s q)
  | .implies p q=>implication (full n s p) (full n s q)
  | .not p=>.neg (full n s p)
  | .allN p=>.all .num (full (liftN n) (fun j=>wk .num (s j)) p)
  | .someN p=>.ex .num (full (liftN n) (fun j=>wk .num (s j)) p)
  | .allS p=>.all .str (full (fun j=>wk .str (n j)) (liftS s) p)
  | .someS p=>.ex .str (full (fun j=>wk .str (n j)) (liftS s) p)

theorem full_exact (M:Interp)(p:ATG.TwoSorted.FullFormula):
    ∀ {k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(n:NT ctx)(s:ST ctx),
      cnSat M x (full n s p)↔ATG.TwoSorted.FullFormula.Holds (reduct M) (nEnv M x n) (sEnv M x s) p:=by
  induction p with
  | bounded p=>intros;exact bounded_exact M p _ _ _
  | falsum=>intros;rfl
  | truth=>intros;change (False→False) ↔ True;tauto
  | and p q hp hq=>intros;simp only [full,cn_and,ATG.TwoSorted.FullFormula.Holds,hp,hq]
  | or p q hp hq=>intros;simp only [full,cn_or,ATG.TwoSorted.FullFormula.Holds,hp,hq]
  | implies p q hp hq=>intros;simp only [full,implication,cn_or,cn_neg,ATG.TwoSorted.FullFormula.Holds,hp,hq];tauto
  | not p hp=>intros;simp only [full,cn_neg,ATG.TwoSorted.FullFormula.Holds,hp]
  | allN p hp=>intros;simp only [full,cn_all,ATG.TwoSorted.FullFormula.Holds,hp,liftN_exact,unchangedS];rfl
  | someN p hp=>intros;simp only [full,cn_ex,ATG.TwoSorted.FullFormula.Holds,hp,liftN_exact,unchangedS];rfl
  | allS p hp=>intros;simp only [full,cn_all,ATG.TwoSorted.FullFormula.Holds,hp,unchangedN,liftS_exact];rfl
  | someS p hp=>intros;simp only [full,cn_ex,ATG.TwoSorted.FullFormula.Holds,hp,unchangedN,liftS_exact];rfl

#print axioms wk_exact
#print axioms liftN_exact
#print axioms liftS_exact
#print axioms unchangedN
#print axioms unchangedS
#print axioms bounded_exact
#print axioms full_exact
end
end ATG.PaperII.ActualOldLanguageReduct1068
