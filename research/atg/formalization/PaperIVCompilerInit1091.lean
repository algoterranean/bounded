import PaperIVCompilerForest1091

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVVerifier1088 PNP.TM PNP.Strings PNP.Complexity

structure PrefixRun where
  answer:Bool⊕U
  ticks:Nat

/-- Reads a prefix bit at an actual unary address, or returns remaining
    witness index once the prefix tape ends. -/
def prefixScan : List Bool→U→PrefixRun
  | [], j=>⟨.inr j,1⟩
  | b::_, []=>⟨.inl b,1⟩
  | _::bs,_::js=>let r:=prefixScan bs js; ⟨r.answer,r.ticks+1⟩

theorem prefixScan_exact (p:List Bool) (j:Nat):
    (prefixScan p (u j)).answer=
      if h:j<p.length then .inl p[j] else .inr (u (j-p.length)) := by
  induction p generalizing j with
  | nil=>simp [prefixScan]
  | cons b bs ih=>
    cases j with
    | zero=>rfl
    | succ j=>
      simp only [u,List.replicate_succ,prefixScan,List.length_cons,Nat.succ_lt_succ_iff,
        List.getElem_cons_succ,Nat.succ_sub_succ_eq_sub]
      exact ih j

theorem prefixScan_cost (p:List Bool) (j:U) :
    (prefixScan p j).ticks≤p.length+1 := by
  induction p generalizing j with
  | nil=>simp [prefixScan]
  | cons b bs ih=>
    cases j with
    | nil=>simp [prefixScan]
    | cons a as=>have h:=ih as; simp [prefixScan]; omega

structure ExprRun where
  expr:Expr U
  ticks:Nat

def cellRaw (p:List Bool) (d j:U) (a:Option Symbol):ExprRun :=
  let r:=prefixScan p j
  match r.answer with
  | .inl b=>⟨.constant (decide (a=some (bitToSymbol b))),r.ticks+1⟩
  | .inr k=>
    let s:=strip d k
    let e:=match s.1 with
    | some _=>.constant (decide (a=none))
    | none=>match a with
      | some .zero=>.neg (.var k)
      | some .one=>.var k
      | _=>.constant false
    ⟨e,r.ticks+s.2+1⟩

theorem cellRaw_exact (p:List Bool) (d j:Nat) (a:Option Symbol) :
    (cellRaw p (u d) (u j) a).expr =
      renameExpr (fun i:Fin d=>u i.val) (cellExpr p d j a) := by
  simp only [cellRaw,cellExpr,prefixScan_exact]
  by_cases h:j<p.length
  · simp [h,renameExpr]
  · simp only [dif_neg h,strip_u]
    by_cases h':j-p.length<d
    · have h'' : ¬(d≤j-p.length):=by omega
      simp only [dif_pos h',if_neg h'']
      cases a with
      | none=>rfl
      | some a=>cases a <;> rfl
    · have h'' : d≤j-p.length:=by omega
      simp [h',h'',renameExpr]

theorem cellRaw_cost (p:List Bool) (d j:Nat) (a:Option Symbol) :
    (cellRaw p (u d) (u j) a).ticks≤p.length+d+3 := by
  have hp:=prefixScan_cost p (u j)
  simp only [cellRaw,prefixScan_exact]
  by_cases h:j<p.length
  · simp only [dif_pos h]; omega
  · simp only [dif_neg h,(strip_u d (j-p.length)).2]
    have hmin:=Nat.min_le_left d (j-p.length)
    omega

/-- Field-specific generator for actual initialized verifier expression,
    using the explicit scan rather than random access to the prefix. -/
def initRawExpr {n:Nat} (tm:TM n) (input:BitString) (d T:Nat):
    Field n (verifierB input d T)→ExprRun
  | .state t=>⟨.constant (decide (t.val=stateCode (.running tm.start))),t.val+n+2⟩
  | .head a=>⟨.constant (decide (a=initHead input)),input.length+3⟩
  | .left _ a=>⟨.constant (decide (a=none)),1⟩
  | .right i a=>cellRaw (fixedPrefix input) (u d) (u (i.val+1)) a

theorem initRawExpr_exact {n:Nat} (tm:TM n) (input:BitString) (d T:Nat)
    (f:Field n (verifierB input d T)) :
    (initRawExpr tm input d T f).expr=
      renameExpr (fun i:Fin d=>u i.val) (initLayerExpr tm input d T f) := by
  cases f <;> simp [initRawExpr,initLayerExpr,renameExpr,cellRaw_exact]

theorem initRawExpr_cost {n:Nat} (tm:TM n) (input:BitString) (d T:Nat)
    (f:Field n (verifierB input d T)) :
    (initRawExpr tm input d T f).ticks≤2*n+2*input.length+d+7 := by
  cases f with
  | state t=>simp [initRawExpr]; omega
  | head a=>simp [initRawExpr]; omega
  | left i a=>simp [initRawExpr]
  | right i a=>
    have h:=cellRaw_cost (fixedPrefix input) d (i.val+1) a
    rw [ATG.PaperIVVerifier1088.prefix_length] at h
    simp only [initRawExpr]
    omega

structure ExprListRun where
  exprs:List (Expr U)
  ticks:Nat

def emitExprs {α:Type} (f:α→ExprRun):List α→ExprListRun
  | []=>⟨[],1⟩
  | a::as=>let r:=f a;let z:=emitExprs f as
            ⟨r.expr::z.exprs,r.ticks+z.ticks+1⟩

theorem emitExprs_exact {α:Type} (f:α→ExprRun) (xs:List α) :
    (emitExprs f xs).exprs=xs.map (fun a=>(f a).expr) := by
  induction xs with
  | nil=>rfl
  | cons a as ih=>simp [emitExprs,ih]

theorem emitExprs_cost {α:Type} (f:α→ExprRun) (xs:List α) (N:Nat)
    (h:∀ a∈xs,(f a).ticks≤N) :
    (emitExprs f xs).ticks≤1+xs.length*(N+1) := by
  induction xs with
  | nil=>simp [emitExprs]
  | cons a as ih=>
    have hh:=h a (by simp)
    have ht:=ih (fun b hb=>h b (by simp [hb]))
    simp only [emitExprs,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem fieldAt_list (n B:Nat) : List.ofFn (fieldAt (n:=n) (B:=B))=fields n B := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [List.getElem_ofFn,fieldAt]

def initTemplate {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):FamilyRun :=
  let es:=emitExprs (initRawExpr tm x d T) (fields n (verifierB x d T))
  let r:=compileForestRaw (u d) es.exprs
  ⟨r.result,es.ticks+r.ticks+2*x.length+3⟩

theorem initExprList_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    (emitExprs (initRawExpr tm x d T) (fields n (verifierB x d T))).exprs=
    (List.ofFn (fun i:Fin (fields n (verifierB x d T)).length=>initLayerExpr tm x d T (fieldAt i))).map
      (renameExpr (fun i:Fin d=>u i.val)) := by
  rw [emitExprs_exact,List.map_ofFn]
  simp only [initRawExpr_exact,Function.comp_def]
  rw [show (List.ofFn (fun i:Fin (fields n (verifierB x d T)).length=>
       renameExpr (fun j:Fin d=>u j.val) (initLayerExpr tm x d T (fieldAt i)))) =
     (List.ofFn (fieldAt (n:=n) (B:=verifierB x d T))).map
       (fun a=>renameExpr (fun j:Fin d=>u j.val) (initLayerExpr tm x d T a)) from by
         simp [List.map_ofFn,Function.comp_def]]
  rw [fieldAt_list]
  rfl

theorem initTemplate_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    (initTemplate tm x d T).result=rawFamily (initFamily tm x d T) := by
  simp only [initTemplate,initExprList_exact,initFamily]
  exact compileFamilyRaw_exact (fun i:Fin (fields n (verifierB x d T)).length=>initLayerExpr tm x d T (fieldAt i))

theorem initTemplate_cost {n:Nat} (tm:TM n) (x:BitString) (d T N:Nat)
    (hd:d≤N) (hF:8*(fields n (verifierB x d T)).length≤N) :
    (initTemplate tm x d T).ticks≤
      1+(fields n (verifierB x d T)).length*(2*n+2*x.length+d+8)+
      (1+2*(fields n (verifierB x d T)).length*(200*(N+1)^3)+
       (fields n (verifierB x d T)).length*(100*(N+1)^3+1))+2*x.length+3 := by
  have he:=emitExprs_cost (initRawExpr tm x d T) (fields n (verifierB x d T))
    (2*n+2*x.length+d+7) (fun a _=>initRawExpr_cost tm x d T a)
  have hc:=compileFamilyRaw_cost
    (fun i:Fin (fields n (verifierB x d T)).length=>initLayerExpr tm x d T (fieldAt i))
    N 2 hd (by omega) (by omega) (fun i=>init_layer_size tm x d T (fieldAt i))
  simp only [initTemplate]
  rw [initExprList_exact]
  change (compileForestRaw (u d) ((List.ofFn (fun i:Fin (fields n (verifierB x d T)).length=>initLayerExpr tm x d T (fieldAt i))).map
    (renameExpr (fun i:Fin d=>u i.val)))).ticks≤_ at hc
  rw [Nat.mul_comm (fields n (verifierB x d T)).length 2] at hc
  have hprod : (fields n (verifierB x d T)).length * (2*n+2*x.length+d+7+1) = (fields n (verifierB x d T)).length*(2*n+2*x.length+d+8) := by congr 1
  rw [hprod] at he
  omega

end ATG.PaperIVCompiler1090
