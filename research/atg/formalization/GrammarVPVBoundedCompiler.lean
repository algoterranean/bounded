import GrammarVPVCodedLK

/-! Actual compiler from typed bounded-number formulas to CN open
formation-code matrices, using bounded minimization. -/
namespace ATG.GrammarVPVBoundedCompiler
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVLanguage
open ATG.GrammarVPVFormation ATG.GrammarVPVFormedPower ATG.GrammarVPVAxiomSchemas
noncomputable section

def sizeTerm {k : Nat} {ctx : Fin k→Ty} (j : Fin k) : CTerm k ctx Ty.num :=
  match h : ctx j with
  | .num => h ▸ (CTerm.var j)
  | .str => clen (h ▸ (CTerm.var j))

theorem eval_cast {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) {s t : Ty}
    (h : s=t) (a : CTerm k ctx s) :
    eval x (realizeTerm (h ▸ a))=h ▸ eval x (realizeTerm a) := by cases h; rfl

theorem size_cast {s t : Ty} (h : s=t) (v : Car s) :
    size t (h ▸ v)=size s v := by cases h; rfl

theorem sizeTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (j : Fin k) :
    eval x (realizeTerm (sizeTerm j))=size (ctx j) (x j) := by
  unfold sizeTerm
  split
  · rename_i h
    rw [eval_cast]
    exact size_cast h (x j)
  · rename_i h
    change size Ty.str (eval x (realizeTerm (h ▸ CTerm.var j)))=_
    rw [eval_cast]
    exact size_cast h (x j)

def baseTerm {k : Nat} {ctx : Fin k→Ty} : Base ctx→CTerm k ctx Ty.num
  | .zero=>zT
  | .one=>oT
  | .sizeVar j=>sizeTerm j
  | .add a b=>cplus (baseTerm a) (baseTerm b)
  | .mul a b=>cmul (baseTerm a) (baseTerm b)

theorem baseTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (t : Base ctx) :
    eval x (realizeTerm (baseTerm t))=t.op.run x := by
  induction t with
  | zero=>rfl
  | one=>rfl
  | sizeVar j=>exact sizeTerm_value x j
  | add a b ha hb=>
    change (eval x (realizeTerm (baseTerm a)) : Nat)+eval x (realizeTerm (baseTerm b))=
      (a.op.run x : Nat)+b.op.run x
    rw [ha,hb]
  | mul a b ha hb=>
    change (eval x (realizeTerm (baseTerm a)) : Nat)*eval x (realizeTerm (baseTerm b))=
      (a.op.run x : Nat)*b.op.run x
    rw [ha,hb]

inductive BFormula : {k : Nat}→(Fin k→Ty)→Type where
  | atom {k : Nat} {ctx : Fin k→Ty} (p : CMatrix k ctx) : BFormula ctx
  | neg {k : Nat} {ctx : Fin k→Ty} (p : BFormula ctx) : BFormula ctx
  | and {k : Nat} {ctx : Fin k→Ty} (p q : BFormula ctx) : BFormula ctx
  | ex {k : Nat} {ctx : Fin k→Ty} (t : Base ctx) (p : BFormula (prepend ctx)) : BFormula ctx

def BFormula.or {k : Nat} {ctx : Fin k→Ty} (p q : BFormula ctx) : BFormula ctx :=
  .neg (.and (.neg p) (.neg q))
def BFormula.all {k : Nat} {ctx : Fin k→Ty} (t : Base ctx) (p : BFormula (prepend ctx)) : BFormula ctx :=
  .neg (.ex t (.neg p))

def bsat : {k : Nat}→{ctx : Fin k→Ty}→Env ctx→BFormula ctx→Prop
  | _,_,x,.atom p=>satisfies x (realizeMatrix p)
  | _,_,x,.neg p=>¬bsat x p
  | _,_,x,.and p q=>bsat x p ∧ bsat x q
  | _,_,x,.ex t p=>∃ z < (t.op.run x : Nat),bsat (extend z x) p

def compile : {k : Nat}→{ctx : Fin k→Ty}→BFormula ctx→CMatrix k ctx
  | _,_,.atom p=>p
  | _,_,.neg p=>cneg (compile p)
  | _,_,.and p q=>cand (compile p) (compile q)
  | _,_,.ex t p=>below (compile p) t (baseTerm t)

theorem compile_correct {k : Nat} {ctx : Fin k→Ty} (p : BFormula ctx) (x : Env ctx) :
    satisfies x (realizeMatrix (compile p)) ↔ bsat x p := by
  induction p with
  | atom p=>rfl
  | neg p ih=>simp only [compile,sat_neg,bsat,ih]
  | and p q hp hq=>simp only [compile,sat_and,bsat,hp,hq]
  | ex t p ih=>
    simp only [compile,bsat]
    rw [sat_below _ _ _ x (baseTerm_value x t)]
    exact exists_congr fun z=>and_congr_right fun _=>ih (extend z x)

theorem bsat_or {k : Nat} {ctx : Fin k→Ty} (p q : BFormula ctx) (x : Env ctx) :
    bsat x (BFormula.or p q) ↔ bsat x p ∨ bsat x q := by
  simp only [BFormula.or,bsat]; tauto

theorem bsat_all {k : Nat} {ctx : Fin k→Ty} (t : Base ctx)
    (p : BFormula (prepend ctx)) (x : Env ctx) :
    bsat x (BFormula.all t p) ↔ ∀ z<(t.op.run x : Nat),bsat (extend z x) p := by
  simp only [BFormula.all,bsat]
  push_neg; rfl

def bcomp {k : Nat} {ctx : Fin k→Ty} (p : BFormula (prepend ctx)) (t : Base ctx) :
    Code k ctx Ty.str := .comp (compile p) t

theorem bcomp_bit {k : Nat} {ctx : Fin k→Ty} (p : BFormula (prepend ctx)) (t : Base ctx)
    (x : Env ctx) (z : Nat) :
    ATG.NonstandardStrings.rawBit z ((realizeCode (bcomp p t)).run x).val ↔
      z<(t.op.run x : Nat) ∧ bsat (extend z x) p := by
  change ATG.NonstandardStrings.rawBit z ((comp (predicate (realizeMatrix (compile p))) t.op).run x).val ↔ _
  rw [eq537]
  exact and_congr_right fun _=>compile_correct _ _

theorem bcomp_length {k : Nat} {ctx : Fin k→Ty} (p : BFormula (prepend ctx)) (t : Base ctx)
    (x : Env ctx) : ((realizeCode (bcomp p t)).run x).val.length≤(t.op.run x : Nat) :=
  bits_length _ _

#print axioms eval_cast
#print axioms size_cast
#print axioms sizeTerm_value
#print axioms baseTerm_value
#print axioms compile_correct
#print axioms bsat_or
#print axioms bsat_all
#print axioms bcomp_bit
#print axioms bcomp_length
end
end ATG.GrammarVPVBoundedCompiler
