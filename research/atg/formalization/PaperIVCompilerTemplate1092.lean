import PaperIVCompilerLayerEmit1092

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVVerifier1088 PNP.TM PNP.Strings

/-- Actual raw-field index scan compares literal unary records. -/
def tokenScan (f:RawField) (W:U):List RawField→Run
  | []=>⟨[],1⟩
  | a::as=>if a=f then ⟨[],W.length+1⟩
           else let r:=tokenScan f W as; ⟨()::r.value,r.ticks+W.length+1⟩

theorem tokenScan_exact {n B:Nat} (f:Field n B) (W:U) (fs:List (Field n B)):
    (tokenScan (fieldToken f) W (fs.map fieldToken)).value=u (fs.idxOf f) := by
  induction fs with
  | nil=>rfl
  | cons a as ih=>
    by_cases h:a=f
    · subst a; simp [tokenScan,u]
    · simp [tokenScan,fieldToken_inj,h,ih,u,List.replicate_succ]

theorem tokenScan_cost (f:RawField) (W:U) (fs:List RawField):
    (tokenScan f W fs).ticks≤1+fs.length*(W.length+1) := by
  induction fs with
  | nil=>simp [tokenScan]
  | cons a as ih=>simp only [tokenScan,List.length_cons,Nat.add_mul,Nat.one_mul];split <;> simp <;> omega

def renameTokens (W:U) (fs:List RawField):Expr RawField→ExprRun
  | .constant b=>⟨.constant b,1⟩
  | .var f=>let r:=tokenScan f W fs; ⟨.var r.value,r.ticks+1⟩
  | .neg a=>let r:=renameTokens W fs a; ⟨.neg r.expr,r.ticks+1⟩
  | .and a b=>let r:=renameTokens W fs a;let s:=renameTokens W fs b
              ⟨.and r.expr s.expr,r.ticks+s.ticks+1⟩
  | .or a b=>let r:=renameTokens W fs a;let s:=renameTokens W fs b
              ⟨.or r.expr s.expr,r.ticks+s.ticks+1⟩

theorem renameTokens_exact {n B:Nat} (W:U) (fs:List (Field n B)) (e:Expr (Field n B)):
    (renameTokens W (fs.map fieldToken) (renameExpr fieldToken e)).expr=
      (scanRename W fs e).expr := by
  induction e <;> simp [renameTokens,scanRename,renameExpr,tokenScan_exact,fieldScan_exact, *]

theorem renameTokens_cost (W:U) (fs:List RawField) (e:Expr RawField):
    (renameTokens W fs e).ticks≤e.size*(2+fs.length*(W.length+1)) := by
  induction e with
  | constant b=>simp [renameTokens,Expr.size];omega
  | var f=>have h:=tokenScan_cost f W fs; simp [renameTokens,Expr.size];omega
  | neg a ih=>simp [renameTokens,Expr.size,Nat.add_mul];omega
  | and a b ha hb=>simp [renameTokens,Expr.size,Nat.add_mul];omega
  | or a b ha hb=>simp [renameTokens,Expr.size,Nat.add_mul];omega

def buildStepExpr (n B:U) (ts:List RawTransition) (fs:List RawField) (f:RawField):ExprRun :=
  let a:=emitLayer n B ts f
  let b:=renameTokens (n++B++u 5) fs a.expr
  ⟨b.expr,a.ticks+b.ticks⟩

theorem buildStepExpr_exact {n B:Nat} (tm:TM n) (f:Field n B):
    (buildStepExpr (u n) (u B) (rawTransitionTable tm) (rawFields (u n) (u B)) (fieldToken f)).expr=
      (stepRawExpr tm f).expr := by
  simp only [buildStepExpr,rawFields_exact,emitLayer_exact,u_append,renameTokens_exact,stepRawExpr]

theorem buildStepExpr_cost {n B:Nat} (tm:TM n) (f:Field n B):
    (buildStepExpr (u n) (u B) (rawTransitionTable tm) (rawFields (u n) (u B)) (fieldToken f)).ticks≤
      1+(4*n+1)*20*(n+B+6)+(12+40*n)*(2+(fields n B).length*(n+B+6)) := by
  simp only [buildStepExpr,emitLayer_cost,rawFields_exact,emitLayer_exact,u_append]
  have h:=renameTokens_cost (u (n+B+5)) ((fields n B).map fieldToken) (renameExpr fieldToken (layerExpr tm f))
  simp only [rename_size,List.length_map,u,List.length_replicate] at h
  have hh:=h.trans (Nat.mul_le_mul_right _ (layer_expr_size tm f))
  simpa [u] using Nat.add_le_add_left hh (1+(4*n+1)*20*(n+B+6))

def stepTemplateActual {n B:Nat} (tm:TM n):FamilyRun :=
  let fs:=rawFields (u n) (u B)
  let ts:=rawTransitionTable tm
  let es:=emitExprs (buildStepExpr (u n) (u B) ts fs) fs
  let r:=compileForestRaw (fs.map (fun _=>())) es.exprs
  ⟨r.result,es.ticks+r.ticks+fieldListCost (u n) (u B) + 20*(n+1)^2⟩

theorem stepTemplateActual_exact {n B:Nat} (tm:TM n):
    (stepTemplateActual (B:=B) tm).result=rawFamily (stepFamily (B:=B) tm) := by
  simp only [stepTemplateActual,rawFields_exact,emitExprs_exact,List.map_map,Function.comp_def]
  have hu : (List.map (fun _ : Field n B=>()) (fields n B))=u (fields n B).length := by
    simp [u,List.map_const]
  rw [hu]
  have hh : (List.map (fun a:Field n B=>(buildStepExpr (u n) (u B) (rawTransitionTable tm)
      ((fields n B).map fieldToken) (fieldToken a)).expr) (fields n B))=
      (emitExprs (stepRawExpr tm) (fields n B)).exprs := by
    rw [emitExprs_exact]
    congr 1
    funext f
    rw [←buildStepExpr_exact]
    simp [rawFields_exact]
  rw [hh]
  exact stepTemplate_exact tm

theorem stepTemplateActual_cost {n B:Nat} (tm:TM n) (N:Nat)
    (hF:(fields n B).length≤N) (hs:4*((fields n B).length*(12+40*n))≤N):
    (stepTemplateActual (B:=B) tm).ticks≤
      1+(fields n B).length*(1+(4*n+1)*20*(n+B+6)+(12+40*n)*(2+(fields n B).length*(n+B+6))+1)+
      (1+((fields n B).length*(12+40*n))*(200*(N+1)^3)+
       (fields n B).length*(100*(N+1)^3+1))+
      100*(n+B+4)^2+20*(n+1)^2 := by
  have he:=emitExprs_cost
    (buildStepExpr (u n) (u B) (rawTransitionTable tm) (rawFields (u n) (u B)))
    (rawFields (u n) (u B))
    (1+(4*n+1)*20*(n+B+6)+(12+40*n)*(2+(fields n B).length*(n+B+6))) (by
      intro a ha
      rw [rawFields_exact] at ha
      obtain ⟨f,_,rfl⟩:=List.mem_map.mp ha
      exact buildStepExpr_cost tm f)
  have hc:=compileFamilyRaw_cost
    (fun i:Fin (fields n B).length=>renameExpr fieldIndex (layerExpr tm (fieldAt i)))
    N (12+40*n) hF hF hs (fun i=>by rw [rename_size];exact layer_expr_size tm (fieldAt i))
  have hfield:=fieldListCost_bound n B
  have hu : (List.map (fun _ : RawField=>()) (rawFields (u n) (u B)))=u (fields n B).length:=by
    rw [rawFields_exact,List.map_map]
    simp [u,List.map_const,Function.comp_def]
  have hh : (emitExprs (buildStepExpr (u n) (u B) (rawTransitionTable tm) (rawFields (u n) (u B)))
      (rawFields (u n) (u B))).exprs=(emitExprs (stepRawExpr tm) (fields n B)).exprs := by
    simp only [emitExprs_exact,rawFields_exact,List.map_map,Function.comp_def]
    congr 1
    funext f
    rw [←buildStepExpr_exact]
    simp [rawFields_exact]
  have hlen:(rawFields (u n) (u B)).length=(fields n B).length:=by simp [rawFields_exact]
  rw [hlen] at he
  simp only [stepTemplateActual,hu,hh,stepExprList_exact]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add he hc) hfield) _

end ATG.PaperIVCompiler1090
