import PaperIILiteralNativeSentence
import MonotoneTV0

/-! Explicit old-language reduct of an arbitrary formed CN interpretation,
and truth-preserving translation of literal old-language numerical terms.
This does not eliminate the additional formed native checker names. -/
set_option maxHeartbeats 500000
namespace ATG.PaperII.ActualOldLanguageReduct1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVBase ATG.GrammarVPVCodedSubstitution
open ATG.GrammarVPVFormedPower
noncomputable section

def reduct (M:Interp):ATG.TwoSorted.Model where
  Num:=M.carrier .num
  Str:=M.carrier .str
  zero:=M.applyOp (realizeCode Code.zero) Fin.elim0
  one:=M.applyOp (realizeCode Code.one) Fin.elim0
  add:=fun a b=>M.applyOp addOp ![a,b]
  mul:=fun a b=>M.applyOp mulOp ![a,b]
  length:=fun a=>M.applyOp lengthOp (fun _=>a)
  le:=fun a b=>M.applyOp leOp ![a,b]=M.applyOp (realizeCode Code.one) Fin.elim0
  bit:=fun a b=>M.applyOp bitOp (Fin.cases (motive:=fun j=>M.carrier (NS j)) a (fun _=>b))=
    M.applyOp (realizeCode Code.one) Fin.elim0

abbrev NT {k:Nat}(ctx:Fin k→Ty):=Nat→CTerm k ctx .num
abbrev ST {k:Nat}(ctx:Fin k→Ty):=Nat→CTerm k ctx .str

def numTerm {k:Nat}{ctx:Fin k→Ty}(n:NT ctx)(s:ST ctx):ATG.TwoSorted.NTerm→CTerm k ctx .num
  | .var i=>n i
  | .zero=>zT
  | .one=>oT
  | .add a b=>.app .plus ![numTerm n s a,numTerm n s b]
  | .mul a b=>.app .times ![numTerm n s a,numTerm n s b]
  | .length i=>.app .len (fun _=>s i)

def nEnv (M:Interp){k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(n:NT ctx):
    ATG.TwoSorted.NEnv (reduct M):=fun i=>ev M x (realizeTerm (n i))
def sEnv (M:Interp){k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(s:ST ctx):
    ATG.TwoSorted.SEnv (reduct M):=fun i=>ev M x (realizeTerm (s i))

theorem numTerm_exact (M:Interp){k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(n:NT ctx)(s:ST ctx)
    (t:ATG.TwoSorted.NTerm):
    ev M x (realizeTerm (numTerm n s t))=ATG.TwoSorted.evalTerm (reduct M) (nEnv M x n) (sEnv M x s) t:=by
  induction t with
  | var i=>rfl
  | zero=>
    simp only [numTerm,zT,realizeTerm,ev,ATG.TwoSorted.evalTerm,reduct]
    apply congrArg (M.applyOp (realizeCode Code.zero));funext j;exact Fin.elim0 j
  | one=>
    simp only [numTerm,oT,realizeTerm,ev,ATG.TwoSorted.evalTerm,reduct]
    apply congrArg (M.applyOp (realizeCode Code.one));funext j;exact Fin.elim0 j
  | add a b ha hb=>
    change M.applyOp addOp (fun j=>ev M x (realizeTerm (![numTerm n s a,numTerm n s b] j)))=
      M.applyOp addOp ![ATG.TwoSorted.evalTerm (reduct M) (nEnv M x n) (sEnv M x s) a,ATG.TwoSorted.evalTerm (reduct M) (nEnv M x n) (sEnv M x s) b]
    congr 1
    funext j
    fin_cases j <;> assumption
  | mul a b ha hb=>
    change M.applyOp mulOp (fun j=>ev M x (realizeTerm (![numTerm n s a,numTerm n s b] j)))=
      M.applyOp mulOp ![ATG.TwoSorted.evalTerm (reduct M) (nEnv M x n) (sEnv M x s) a,ATG.TwoSorted.evalTerm (reduct M) (nEnv M x n) (sEnv M x s) b]
    congr 1
    funext j
    fin_cases j <;> assumption
  | length i=>rfl

/-- Old-language atoms use exactly the reduct's arithmetic, string length,
equality and membership; no extra formed operation is invoked. -/
theorem le_exact (M:Interp){k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(a b:CTerm k ctx .num):
    cnSat M x (.le a b)↔(reduct M).le (ev M x (realizeTerm a)) (ev M x (realizeTerm b)):=by
  change M.applyOp leOp (fun j=>ev M x (![realizeTerm a,realizeTerm b] j))=
    M.applyOp (realizeCode Code.one) _ ↔
    M.applyOp leOp ![ev M x (realizeTerm a),ev M x (realizeTerm b)]=_
  have he:(fun j=>ev M x (![realizeTerm a,realizeTerm b] j))=
      ![ev M x (realizeTerm a),ev M x (realizeTerm b)]:=by funext j;fin_cases j <;> rfl
  rw [he]
  have h0:(fun j:Fin 0=>ev M x (Fin.elim0 j : Term ctx .num))= (Fin.elim0 : Fin 0→M.carrier .num):=by funext j;exact Fin.elim0 j
  rw [h0]

theorem bit_exact (M:Interp){k:Nat}{ctx:Fin k→Ty}(x:IEnv M ctx)(a:CTerm k ctx .num)(b:CTerm k ctx .str):
    cnSat M x (.bit a b)↔(reduct M).bit (ev M x (realizeTerm a)) (ev M x (realizeTerm b)):=by
  change M.applyOp bitOp (fun j=>ev M x (Fin.cases (motive:=fun j=>Term ctx (NS j))
    (realizeTerm a) (fun _=>realizeTerm b) j))=M.applyOp (realizeCode Code.one) _ ↔ _
  unfold reduct
  have he:(fun j=>ev M x (Fin.cases (motive:=fun j=>Term ctx (NS j))
      (realizeTerm a) (fun _=>realizeTerm b) j))=
      Fin.cases (motive:=fun j=>M.carrier (NS j)) (ev M x (realizeTerm a)) (fun _=>ev M x (realizeTerm b)):=by
    funext j;refine Fin.cases ?_ (fun i=>?_) j <;> rfl
  rw [he]
  have h0:(fun j:Fin 0=>ev M x (Fin.elim0 j : Term ctx .num))= (Fin.elim0 : Fin 0→M.carrier .num):=by funext j;exact Fin.elim0 j
  rw [h0]

#print axioms numTerm_exact
#print axioms le_exact
#print axioms bit_exact
end
end ATG.PaperII.ActualOldLanguageReduct1068
