import PaperIILiteralNativeSentence
import GrammarVPVBoundedCompiler
import PaperINativeFormula
/-! Literal compiler from the existing old bounded-number native checker
syntax into intrinsic CN formed functions. Variables are mapped to the
actual typed positions; bounds are original polynomial base expressions.
No opaque operation leaf or arbitrary truth predicate is introduced. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.OldBoundedCompiler
open ATG.TwoSorted
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVBase
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
abbrev Bits := PaperI.Native.Bits
abbrev LM := PaperI.NativeFormula.listModel

structure Binding {k : Nat} (ctx : Fin k→Ty) where
  num : Nat→Base ctx
  str : Nat→Fin k
  strType : ∀ i,ctx (str i)=Ty.str

def shiftBase {k : Nat} {ctx : Fin k→Ty} : Base ctx→Base (prepend ctx)
  | .zero=>.zero
  | .one=>.one
  | .sizeVar j=>.sizeVar j.succ
  | .add a b=>.add (shiftBase a) (shiftBase b)
  | .mul a b=>.mul (shiftBase a) (shiftBase b)

theorem shiftBase_value {k : Nat} {ctx : Fin k→Ty} (b : Base ctx) (a : Env ctx) (n : Nat) :
    (shiftBase b).op.run (extend n a)=b.op.run a := by
  induction b with
  | zero=>rfl
  | one=>rfl
  | sizeVar j=>rfl
  | add x y hx hy=>simp only [shiftBase,Base.op,badd,hx,hy]
  | mul x y hx hy=>simp only [shiftBase,Base.op,bmul,hx,hy]

def weakenBinding {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) : Binding (prepend ctx) where
  num i:=shiftBase (v.num i)
  str i:=(v.str i).succ
  strType i:=v.strType i

def bindNumber {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) : Binding (prepend ctx) where
  num i:=match i with | 0=>.sizeVar 0 | i+1=>shiftBase (v.num i)
  str i:=(v.str i).succ
  strType i:=v.strType i

def stringTerm {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (i : Nat) : CTerm k ctx .str :=
  v.strType i ▸ CTerm.var (v.str i)

def stringVal {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (i : Nat) : Car .str :=
  v.strType i ▸ a (v.str i)

def oldNum {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) : NEnv LM :=
  fun i=>(v.num i).op.run a
def oldStr {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) : SEnv LM :=
  fun i=>(stringVal v a i).val

theorem stringTerm_value {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (i : Nat) :
    eval a (realizeTerm (stringTerm v i))=stringVal v a i := by
  exact eval_cast a (v.strType i) (CTerm.var (v.str i))

theorem weaken_num {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (n : Nat) :
    oldNum (weakenBinding v) (extend n a)=oldNum v a := by
  funext i
  exact shiftBase_value _ _ _

theorem weaken_str {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (n : Nat) :
    oldStr (weakenBinding v) (extend n a)=oldStr v a := rfl

theorem bind_num {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (n : Nat) :
    oldNum (bindNumber v) (extend n a)=ATG.TwoSorted.push n (oldNum v a) := by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>exact shiftBase_value _ _ _

theorem bind_str {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (n : Nat) :
    oldStr (bindNumber v) (extend n a)=oldStr v a := rfl

def oldBase {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) : NTerm→Base ctx
  | .var i=>v.num i
  | .zero=>.zero
  | .one=>.one
  | .length i=>.sizeVar (v.str i)
  | .add a b=>.add (oldBase v a) (oldBase v b)
  | .mul a b=>.mul (oldBase v a) (oldBase v b)

theorem oldBase_value {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (t : NTerm) :
    (oldBase v t).op.run a=evalTerm LM (oldNum v a) (oldStr v a) t := by
  induction t with
  | var i=>rfl
  | zero=>rfl
  | one=>rfl
  | length i=>
    exact size_cast (v.strType i) (a (v.str i)) |>.symm
  | add l r hl hr=>simp only [oldBase,Base.op,badd,evalTerm,PaperI.NativeFormula.listModel,hl,hr];rfl
  | mul l r hl hr=>simp only [oldBase,Base.op,bmul,evalTerm,PaperI.NativeFormula.listModel,hl,hr];rfl

def oldTerm {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (t : NTerm) := baseTerm (oldBase v t)

theorem oldTerm_value {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx) (t : NTerm) :
    eval a (realizeTerm (oldTerm v t))=evalTerm LM (oldNum v a) (oldStr v a) t :=
  (baseTerm_value a _).trans (oldBase_value v a t)

def translate : {k : Nat}→{ctx : Fin k→Ty}→Binding ctx→ATG.TwoSorted.Formula→BFormula ctx
  | _,_,_,.falsum=>.atom .falsum
  | _,_,_,.truth=>.neg (.atom .falsum)
  | _,_,v,.eq a b=>.atom (.equal (oldTerm v a) (oldTerm v b))
  | _,_,v,.le a b=>.atom (.le (oldTerm v a) (oldTerm v b))
  | _,_,v,.strEq a b=>.atom (.equal (stringTerm v a) (stringTerm v b))
  | _,_,v,.bit a j=>.atom (.bit (oldTerm v a) (stringTerm v j))
  | _,_,v,.not p=>.neg (translate v p)
  | _,_,v,.and p q=>.and (translate v p) (translate v q)
  | _,_,v,.or p q=>BFormula.or (translate v p) (translate v q)
  | _,_,v,.implies p q=>BFormula.or (.neg (translate v p)) (translate v q)
  | _,_,v,.someLE t p=>.ex (.add (oldBase v t) .one) (translate (bindNumber v) p)
  | _,_,v,.allLE t p=>BFormula.all (.add (oldBase v t) .one) (translate (bindNumber v) p)

theorem translate_exact (p : ATG.TwoSorted.Formula) {k : Nat} {ctx : Fin k→Ty}
    (v : Binding ctx) (a : Env ctx) :
    bsat a (translate v p) ↔ Eval LM (oldNum v a) (oldStr v a) p := by
  induction p generalizing k with
  | falsum=>rfl
  | truth=>simp [translate,bsat,realizeMatrix,satisfies,Eval]
  | eq l r=>simp [translate,bsat,realizeMatrix,satisfies,Eval,oldTerm_value]
  | le l r=>simp [translate,bsat,realizeMatrix,eval_le,Eval,oldTerm_value,PaperI.NativeFormula.listModel]
  | strEq i j=>
    simp only [translate,bsat,realizeMatrix,satisfies,stringTerm_value,Eval,oldStr]
    exact Subtype.val_inj.symm
  | bit t j=>
    simp only [translate,bsat,realizeMatrix,eval_bit,Eval,oldTerm_value,stringTerm_value]
    simp [rawBit,oldStr,PaperI.NativeFormula.listModel,List.getD_eq_getElem?_getD]
  | not p ih=>simp [translate,bsat,Eval,ih]
  | and p q hp hq=>simp [translate,bsat,Eval,hp,hq]
  | or p q hp hq=>simp [translate,bsat_or,Eval,hp,hq]
  | implies p q hp hq=>
    simp only [translate,bsat_or,bsat,Eval,hp,hq]
    tauto
  | someLE t p ih=>
    simp only [translate,bsat,Base.op,badd,bconst,oldBase_value,Eval,PaperI.NativeFormula.listModel]
    apply exists_congr
    intro n
    rw [ih,bind_num,bind_str]
    apply and_congr_left
    intro _
    change (n : Nat) < (show Nat from evalTerm LM (oldNum v a) (oldStr v a) t) + 1 ↔ n≤ (show Nat from evalTerm LM (oldNum v a) (oldStr v a) t)
    exact Nat.lt_succ_iff
  | allLE t p ih=>
    simp only [translate,bsat_all,Base.op,badd,bconst,oldBase_value,Eval,PaperI.NativeFormula.listModel]
    apply forall_congr'
    intro n
    rw [ih,bind_num,bind_str]
    apply imp_congr _ Iff.rfl
    change (n : Nat) < (show Nat from evalTerm LM (oldNum v a) (oldStr v a) t) + 1 ↔ n≤ (show Nat from evalTerm LM (oldNum v a) (oldStr v a) t)
    exact Nat.lt_succ_iff

/-- A genuine intrinsic formed decision symbol for every explicitly
specified bounded-number old formula. No result depends on selecting
a particular raw finite input or its truth value. -/
def formulaCode {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (p : ATG.TwoSorted.Formula) :
    Code k ctx .num := decision (compile (translate (weakenBinding v) p))

theorem formulaCode_exact {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (p : ATG.TwoSorted.Formula)
    (a : Env ctx) :
    (realizeCode (formulaCode v p)).run a=1 ↔ Eval LM (oldNum v a) (oldStr v a) p := by
  rw [formulaCode,decision_one,compile_correct,translate_exact,weaken_num,weaken_str]

#print axioms shiftBase_value
#print axioms stringTerm_value
#print axioms weaken_num
#print axioms weaken_str
#print axioms bind_num
#print axioms bind_str
#print axioms oldBase_value
#print axioms oldTerm_value
#print axioms translate_exact
#print axioms formulaCode_exact
end
end ATG.PaperII.OldBoundedCompiler
