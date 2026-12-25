import PaperIIBinaryCNBase1071
import PaperIIActualOldLanguageFormula1068
/-! Closure of the actual intrinsic CN formation syntax under
composition of genuine string-valued terms. Explicit polynomial
size bound derived from the actual Op.exponent at every application;
the reified function is literal comprehension, not an opaque code. -/
namespace ATG.PaperII.BinaryCNComposition1071
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVBase ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVCodedSubstitution
open ATG.GrammarVPVProofSemantics ATG.PaperII.ActualOldLanguageReduct1068
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
open scoped BigOperators

def powerBase {k:Nat}{ctx:Fin k→Ty}(b:Base ctx):Nat→Base ctx
  | 0=>.one
  | n+1=>.mul (powerBase b n) b
theorem powerBase_value {k:Nat}{ctx:Fin k→Ty}(b:Base ctx)(d:Nat)(x:Env ctx):
    (powerBase b d).op.run x=(b.op.run x:Nat)^d:=by
  induction d with
  | zero=>rfl
  | succ d ih=>simp only [powerBase,Base.op,bmul,ih,Nat.pow_succ]

def sumBase {k:Nat}{ctx:Fin k→Ty}:{n:Nat}→(Fin n→Base ctx)→Base ctx
  | 0,_=>.zero
  | n+1,f=>.add (f 0) (sumBase (fun j=>f j.succ))
theorem sumBase_value {k:Nat}{ctx:Fin k→Ty}:
    {n:Nat}→(f:Fin n→Base ctx)→(x:Env ctx)→(sumBase f).op.run x=∑ j,(f j).op.run x
  | 0,f,x=>by simp [sumBase,Base.op,bconst]
  | n+1,f,x=>by
    simp only [sumBase,Base.op,badd,Fin.sum_univ_succ,sumBase_value]

def termCap {k:Nat}{ctx:Fin k→Ty}:{s:Ty}→CTerm k ctx s→Base ctx
  | _,.var j=>.sizeVar j
  | _,.app f ts=>powerBase (.add (.add .one .one) (sumBase (fun j=>termCap (ts j)))) (realizeCode f).exponent

theorem term_size {k:Nat}{ctx:Fin k→Ty}:
    {s:Ty}→(t:CTerm k ctx s)→(x:Env ctx)→
      size s (eval x (realizeTerm t))≤(termCap t).op.run x
  | _,.var j,x=>by rfl
  | _,.app f ts,x=>by
    rw [termCap,powerBase_value]
    simp only [Base.op,badd,bconst,sumBase_value]
    change size _ ((realizeCode f).run (fun j=>eval x (realizeTerm (ts j))))≤_
    apply ((realizeCode f).bound _).trans
    apply Nat.pow_le_pow_left _ _
    apply Nat.add_le_add_left
    exact Finset.sum_le_sum (fun j _=>term_size (ts j) x)

def strTermCode {k:Nat}{ctx:Fin k→Ty}(t:CTerm k ctx .str):Code k ctx .str:=
  .comp (.bit (.var 0) (ctsubst (cweakSub .num) t)) (termCap t)

theorem strTermCode_exact {k:Nat}{ctx:Fin k→Ty}(t:CTerm k ctx .str)(x:Env ctx):
    (realizeCode (strTermCode t)).run x=eval x (realizeTerm t):=by
  apply Subtype.ext
  apply canon_ext ((realizeCode (strTermCode t)).run x).property (eval x (realizeTerm t)).property
  intro i
  change rawBit i ((GrammarVPVSchemes.comp (predicate (realizeMatrix
    (.bit (.var 0) (ctsubst (cweakSub .num) t)))) (termCap t).op).run x).val↔_
  rw [eq537]
  have hw:eval (extend i x) (realizeTerm (ctsubst (cweakSub .num) t))=eval x (realizeTerm t):=by
    simpa only [ev_std,wk] using (wk_exact Std x i t (s:=.num))
  unfold predicate
  rw [realizeMatrix,eval_bit,hw]
  change (i<(termCap t).op.run x∧rawBit i (eval x (realizeTerm t)).val)↔_
  exact ⟨And.right,fun h=>⟨lt_of_lt_of_le (rawBit_lt h) (term_size t x),h⟩⟩

#print axioms powerBase_value
#print axioms sumBase_value
#print axioms term_size
#print axioms strTermCode_exact
end
end ATG.PaperII.BinaryCNComposition1071
