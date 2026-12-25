import PaperIVExprCross1089

/-! Flatten the complete actual verifier layer network to the existing
strict-prior typed Program. The field list is actually enumerated;
each layer output feeds the actual corresponding next-layer input.
Gate count grows additively rather than substituting expression trees. -/
namespace ATG.PaperIVExprProgram1089
open ATG.PaperIVVerifier1088 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open PNP.TM PNP.Strings PNP.Complexity

deriving instance DecidableEq for Field

def fieldIndex {n B:Nat} (f:Field n B) : Fin (fields n B).length :=
  ⟨(fields n B).idxOf f,List.idxOf_lt_length_iff.mpr (field_mem n B f)⟩
def fieldAt {n B:Nat} (i:Fin (fields n B).length):Field n B :=
  (fields n B)[i.val]

theorem field_index_exact {n B:Nat} (f:Field n B) : fieldAt (fieldIndex f)=f :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (field_mem n B f))

def renameExpr {α β:Type} (map:α→β) : Expr α→Expr β
  | .constant b=>.constant b
  | .var a=>.var (map a)
  | .neg e=>.neg (renameExpr map e)
  | .and a b=>.and (renameExpr map a) (renameExpr map b)
  | .or a b=>.or (renameExpr map a) (renameExpr map b)

theorem rename_eval {α β:Type} (map:α→β) (a:β→Bool) (f:Expr α) :
    (renameExpr map f).eval a=f.eval (a∘map) := by
  induction f <;> simp [renameExpr,Expr.eval, *]
theorem rename_size {α β:Type} (map:α→β) (f:Expr α) :
    (renameExpr map f).size=f.size := by
  induction f <;> simp [renameExpr,Expr.size, *]

def stepFamily {n B:Nat} (tm:TM n):Family (fields n B).length (fields n B).length :=
  compileFamily (fun i=>renameExpr fieldIndex (layerExpr tm (fieldAt i)))

theorem step_family_exact {n B:Nat} (tm:TM n) (a:Fin (fields n B).length→Bool)
    (i:Fin (fields n B).length) :
    outValue (stepFamily tm).G a ((stepFamily tm).out i)=
      exprStep tm (fun f=>a (fieldIndex f)) (fieldAt i) := by
  unfold stepFamily
  rw [family_exact,rename_eval]
  rfl

theorem step_family_size {n B:Nat} (tm:TM n) :
    (stepFamily (B:=B) tm).gates≤4*(fields n B).length*(12+40*n) := by
  apply family_size
  intro i
  rw [rename_size]
  exact layer_expr_size tm (fieldAt i)

def verifierB (input:BitString) (d T:Nat) := 2*input.length+2+d+T

def initFamily {n:Nat} (tm:TM n) (input:BitString) (d T:Nat):Family d (fields n (verifierB input d T)).length :=
  compileFamily (fun i=>initLayerExpr tm input d T (fieldAt i))

theorem init_family_exact {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) (a:Fin d→Bool)
    (i:Fin (fields n (verifierB input d T)).length) :
    outValue (initFamily tm input d T).G a ((initFamily tm input d T).out i)=
      (initLayerExpr tm input d T (fieldAt i)).eval a :=
  family_exact _ a i

theorem init_family_size {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) :
    (initFamily tm input d T).gates≤4*(fields n (verifierB input d T)).length*2 := by
  apply family_size
  intro i
  exact init_layer_size tm input d T (fieldAt i)

def iterateFamily {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) :
    Nat→Family d (fields n (verifierB input d T)).length
  | 0=>initFamily tm input d T
  | i+1=>compose (iterateFamily tm input d T i) (stepFamily tm)

theorem iterate_family_exact {n:Nat} (tm:TM n) (input:BitString) (d T:Nat)
    (a:Fin d→Bool) (t:Nat) (i:Fin (fields n (verifierB input d T)).length) :
    outValue (iterateFamily tm input d T t).G a ((iterateFamily tm input d T t).out i)=
      exprRun tm (fun f=>(initLayerExpr tm input d T f).eval a) t (fieldAt i) := by
  induction t generalizing i with
  | zero=>exact init_family_exact tm input d T a i
  | succ t ih=>
    rw [iterateFamily,compose_exact,step_family_exact,exprRun]
    have he:(fun f:Field n (verifierB input d T)=>
        outValue (iterateFamily tm input d T t).G a ((iterateFamily tm input d T t).out (fieldIndex f)))=
        (exprRun tm (fun f=>(initLayerExpr tm input d T f).eval a) t) := by
      funext f
      rw [ih (fieldIndex f),field_index_exact]
    rw [he]

theorem iterate_family_size {n:Nat} (tm:TM n) (input:BitString) (d T t:Nat) :
    (iterateFamily tm input d T t).gates≤
      8*(fields n (verifierB input d T)).length+t*(4*(fields n (verifierB input d T)).length*(12+40*n)) := by
  induction t with
  | zero=>
    have h:=init_family_size tm input d T
    simp only [iterateFamily,Nat.zero_mul,Nat.add_zero]
    omega
  | succ t ih=>
    have hs:=step_family_size (B:=verifierB input d T) tm
    simp only [iterateFamily,compose,Nat.add_mul,Nat.one_mul]
    omega

def verifierCompiled {n:Nat} (tm:TM n) (input:BitString) (d T:Nat):Compiled d :=
  let C:=iterateFamily tm input d T T
  ⟨C.gates,C.G,C.out (fieldIndex (.state ⟨n,by omega⟩))⟩

theorem verifier_compiled_exact {n d:Nat} (tm:TM n) (input:BitString) (T:Nat) (a:Fin d→Bool) :
    value (verifierCompiled tm input d T) a=true ↔ acceptsIn tm (encodeSD input (certWord a)) T := by
  change outValue (iterateFamily tm input d T T).G a
    ((iterateFamily tm input d T T).out (fieldIndex (.state ⟨n,by omega⟩)))=true ↔ _
  rw [iterate_family_exact,field_index_exact]
  exact verifier_circuit_exact tm input T a

theorem verifier_compiled_size {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) :
    (verifierCompiled tm input d T).gates≤
      8*(n+6+10*(2*input.length+2+d+T+1))+
        T*(4*(n+6+10*(2*input.length+2+d+T+1))*(12+40*n)) := by
  have h:=iterate_family_size tm input d T T
  simpa [verifierCompiled,fields_length,verifierB] using h

end ATG.PaperIVExprProgram1089
