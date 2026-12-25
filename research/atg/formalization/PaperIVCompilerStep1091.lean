import PaperIVCompilerInit1091

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVVerifier1088 PNP.TM PNP.Strings

/-- Compare two explicit field records by constructor tags and unary index
    token, never by an unbounded arithmetic primitive. -/
def fieldEq {n B:Nat} : Field n B→Field n B→Bool
  | .state i,.state j=>decide (u i.val=u j.val)
  | .head a,.head b=>decide (a=b)
  | .left i a,.left j b=>decide (u i.val=u j.val) && decide (a=b)
  | .right i a,.right j b=>decide (u i.val=u j.val) && decide (a=b)
  | _,_=>false

theorem u_inj {a b:Nat}:u a=u b ↔ a=b := by
  constructor
  · intro h
    have hh:=congrArg List.length h
    simpa [u] using hh
  · rintro rfl; rfl

theorem fieldEq_exact {n B:Nat} (a b:Field n B) : fieldEq a b=decide (a=b) := by
  cases a <;> cases b <;> simp [fieldEq,u_inj,Fin.ext_iff]

/-- Actual serial index scan, writing one unary cell per skipped record.
    Charge full unary-tag comparison budget W per visited field. -/
def fieldScan {n B:Nat} (f:Field n B) (W:U):List (Field n B)→Run
  | []=>⟨[],1⟩
  | a::as=>if fieldEq a f then ⟨[],W.length+1⟩
          else let r:=fieldScan f W as; ⟨()::r.value,r.ticks+W.length+1⟩

theorem fieldScan_exact {n B:Nat} (f:Field n B) (W:U) (fs:List (Field n B)) :
    (fieldScan f W fs).value=u (fs.idxOf f) := by
  induction fs with
  | nil=>rfl
  | cons a as ih=>
    by_cases h:a=f
    · subst a; simp [fieldScan,fieldEq_exact,u,List.idxOf_cons]
    · simp [fieldScan,fieldEq_exact,h,List.idxOf_cons,Ne.symm h,ih,u,List.replicate_succ]

theorem fieldScan_cost {n B:Nat} (f:Field n B) (W:U) (fs:List (Field n B)) :
    (fieldScan f W fs).ticks≤1+fs.length*(W.length+1) := by
  induction fs with
  | nil=>simp [fieldScan]
  | cons a as ih=>
    simp only [fieldScan,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> simp <;> omega

def scanRename {n B:Nat} (W:U) (fs:List (Field n B)) : Expr (Field n B)→ExprRun
  | .constant b=>⟨.constant b,1⟩
  | .var f=>let r:=fieldScan f W fs;⟨.var r.value,r.ticks+1⟩
  | .neg a=>let r:=scanRename W fs a;⟨.neg r.expr,r.ticks+1⟩
  | .and a b=>let r:=scanRename W fs a; let s:=scanRename W fs b
              ⟨.and r.expr s.expr,r.ticks+s.ticks+1⟩
  | .or a b=>let r:=scanRename W fs a; let s:=scanRename W fs b
              ⟨.or r.expr s.expr,r.ticks+s.ticks+1⟩

theorem scanRename_exact {n B:Nat} (W:U) (fs:List (Field n B)) (e:Expr (Field n B)) :
    (scanRename W fs e).expr=renameExpr (fun f=>u (fs.idxOf f)) e := by
  induction e <;> simp [scanRename,renameExpr,fieldScan_exact, *]

theorem scanRename_cost {n B:Nat} (W:U) (fs:List (Field n B)) (e:Expr (Field n B)) :
    (scanRename W fs e).ticks≤e.size*(2+fs.length*(W.length+1)) := by
  induction e with
  | constant b=>simp [scanRename,Expr.size]; omega
  | var f=>have h:=fieldScan_cost f W fs; simp [scanRename,Expr.size]; omega
  | neg a ih=>simp [scanRename,Expr.size,Nat.add_mul]; omega
  | and a b ha hb=>simp [scanRename,Expr.size,Nat.add_mul]; omega
  | or a b ha hb=>simp [scanRename,Expr.size,Nat.add_mul]; omega

theorem rename_comp {α β γ:Type} (f:α→β) (g:β→γ) (e:Expr α) :
    renameExpr g (renameExpr f e)=renameExpr (g∘f) e := by
  induction e <;> simp [renameExpr, *]

/-- The actual fixed verifier transition table generates a single field
expression via layerExpr. Its variable references are serially scanned,
then the raw expression emitter constructs all gate rows. The explicit
cost counts the template renaming and circuit compilation; construction
of layerExpr itself is the separate expression-generation interface. -/
def stepRawExpr {n B:Nat} (tm:TM n) (f:Field n B):ExprRun :=
  scanRename (u (n+B+5)) (fields n B) (layerExpr tm f)

theorem stepRawExpr_exact {n B:Nat} (tm:TM n) (f:Field n B) :
    (stepRawExpr tm f).expr=
      renameExpr (fun i:Fin (fields n B).length=>u i.val) (renameExpr fieldIndex (layerExpr tm f)) := by
  rw [stepRawExpr,scanRename_exact,rename_comp]
  rfl

theorem stepRawExpr_cost {n B:Nat} (tm:TM n) (f:Field n B) :
    (stepRawExpr tm f).ticks≤(12+40*n)*(2+(fields n B).length*(n+B+6)) := by
  have h:=scanRename_cost (u (n+B+5)) (fields n B) (layerExpr tm f)
  unfold stepRawExpr
  simp only [u,List.length_replicate] at h
  exact h.trans (Nat.mul_le_mul_right _ (layer_expr_size tm f))

def stepTemplate {n B:Nat} (tm:TM n):FamilyRun :=
  let es:=emitExprs (stepRawExpr tm) (fields n B)
  let r:=compileForestRaw (u (fields n B).length) es.exprs
  ⟨r.result,es.ticks+r.ticks⟩

theorem stepExprList_exact {n B:Nat} (tm:TM n) :
    (emitExprs (stepRawExpr tm) (fields n B)).exprs=
    (List.ofFn (fun i:Fin (fields n B).length=>renameExpr fieldIndex (layerExpr tm (fieldAt i)))).map
      (renameExpr (fun i:Fin (fields n B).length=>u i.val)) := by
  rw [emitExprs_exact,List.map_ofFn]
  simp only [stepRawExpr_exact,Function.comp_def]
  rw [show (List.ofFn (fun i:Fin (fields n B).length=>
       renameExpr (fun j:Fin (fields n B).length=>u j.val) (renameExpr fieldIndex (layerExpr tm (fieldAt i))))) =
     (List.ofFn (fieldAt (n:=n) (B:=B))).map
       (fun a=>renameExpr (fun j:Fin (fields n B).length=>u j.val) (renameExpr fieldIndex (layerExpr tm a))) from by
         simp [List.map_ofFn,Function.comp_def]]
  rw [fieldAt_list]

theorem stepTemplate_exact {n B:Nat} (tm:TM n) :
    (stepTemplate (B:=B) tm).result=rawFamily (stepFamily (B:=B) tm) := by
  simp only [stepTemplate,stepExprList_exact,stepFamily]
  exact compileFamilyRaw_exact _

theorem stepTemplate_cost {n B:Nat} (tm:TM n) (N:Nat)
    (hF:(fields n B).length≤N) (hs:4*((fields n B).length*(12+40*n))≤N) :
    (stepTemplate (B:=B) tm).ticks≤
      1+(fields n B).length*((12+40*n)*(2+(fields n B).length*(n+B+6))+1)+
      (1+((fields n B).length*(12+40*n))*(200*(N+1)^3)+
       (fields n B).length*(100*(N+1)^3+1)) := by
  have he:=emitExprs_cost (stepRawExpr tm) (fields n B)
    ((12+40*n)*(2+(fields n B).length*(n+B+6))) (fun a _=>stepRawExpr_cost tm a)
  have hc:=compileFamilyRaw_cost
    (fun i:Fin (fields n B).length=>renameExpr fieldIndex (layerExpr tm (fieldAt i)))
    N (12+40*n) hF hF hs (fun i=>by rw [rename_size];exact layer_expr_size tm (fieldAt i))
  simp only [stepTemplate]
  rw [stepExprList_exact]
  exact Nat.add_le_add he hc

end ATG.PaperIVCompiler1090
