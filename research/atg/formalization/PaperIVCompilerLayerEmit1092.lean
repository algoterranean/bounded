import PaperIVCompilerFieldRecords1092

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVVerifier1088 PNP.TM

structure RawTransition where
  src:U
  read:Symbol
  next:U
  write:Symbol
  move:Direction

def rawTransition {n:Nat} (q:Fin n) (s:Symbol) (tr:Transition n):RawTransition:=
  ⟨u q.val,s,u (stateCode tr.nextState),tr.write,tr.move⟩

/-- Fixed machine table enumerated once, in literal state-major order. -/
def rawTransitionTable {n:Nat} (tm:TM n):List RawTransition :=
  (List.finRange n).flatMap (fun q=>alphabet.map (fun s=>rawTransition q s (tm.transition q s)))

theorem rawTransitionTable_length {n:Nat} (tm:TM n):
    (rawTransitionTable tm).length=4*n := by
  simp [rawTransitionTable,List.length_flatMap,alphabet,Nat.mul_comm]

def sideField (l:Bool):U→Option Symbol→RawField :=
  if l then RawField.left else RawField.right

def rawFront (l:Bool) (a:Symbol):Expr RawField :=
  .or (.var (sideField l [] (some a))) (.and (.constant (decide (a=Symbol.blank))) (.var (sideField l [] none)))

def rawPop (B:U) (l:Bool) (i:U) (a:Option Symbol):Expr RawField :=
  match (strip (()::B) (()::i)).1 with
  | none=>.var (sideField l (()::i) a)
  | some _=>.constant (decide (a=none))

def rawPush (l:Bool) (s:Symbol) (i:U) (a:Option Symbol):Expr RawField :=
  match i with
  | []=>.constant (decide (a=some s))
  | _::is=>.var (sideField l is a)

theorem rawFront_exact {n B:Nat} (l:Bool) (a:Symbol):
    rawFront l a=renameExpr fieldToken (frontExpr (n:=n) (B:=B) l a) := by cases l <;> rfl

theorem rawPop_exact {n B:Nat} (l:Bool) (i:Fin (B+1)) (a:Option Symbol):
    rawPop (u B) l (u i.val) a=renameExpr (fieldToken (n:=n) (B:=B)) (popExpr l i a) := by
  have hs:(()::u B)=u (B+1):=rfl
  have hi:(()::u i.val)=u (i.val+1):=rfl
  simp only [rawPop,hs,hi,(strip_u (B+1) (i.val+1)).1]
  by_cases h:i.val+1<B+1
  · have hh : ¬ (B ≤ i.val) := by omega
    cases l <;> simp [hh,popExpr,h,sideField,renameExpr,fieldToken]
  · have hh : B ≤ i.val := by omega
    cases l <;> simp [hh,popExpr,h,sideField,renameExpr,fieldToken]

theorem rawPush_exact {n B:Nat} (l:Bool) (s:Symbol) (i:Fin (B+1)) (a:Option Symbol):
    rawPush l s (u i.val) a=renameExpr (fieldToken (n:=n) (B:=B)) (pushExpr l s i a) := by
  cases h:i.val with
  | zero=>simp [rawPush,pushExpr,h,u,renameExpr]
  | succ j=>
    have hj:i.val≠0:=by omega
    cases l <;> simp [rawPush,pushExpr,h,hj,u,List.replicate_succ,sideField,renameExpr,fieldToken]

def rawAction (B:U) (f:RawField) (tr:RawTransition):Expr RawField :=
  match f with
  | .state i=>.constant (decide (i=tr.next))
  | .head a=>match tr.move with
    | .stay=>.constant (decide (a=tr.write))
    | .left=>rawFront true a
    | .right=>rawFront false a
  | .left i a=>match tr.move with
    | .stay=>.var (.left i a)
    | .left=>rawPop B true i a
    | .right=>rawPush true tr.write i a
  | .right i a=>match tr.move with
    | .stay=>.var (.right i a)
    | .left=>rawPush false tr.write i a
    | .right=>rawPop B false i a

def typedAction {n B:Nat} (f:Field n B) (tr:Transition n):Expr (Field n B) :=
  match f with
  | .state t=>.constant (decide (t.val=stateCode tr.nextState))
  | .head s=>match tr.move with
    | .stay=>.constant (decide (s=tr.write))
    | .left=>frontExpr true s
    | .right=>frontExpr false s
  | .left i a=>match tr.move with
    | .stay=>.var (.left i a)
    | .left=>popExpr true i a
    | .right=>pushExpr true tr.write i a
  | .right i a=>match tr.move with
    | .stay=>.var (.right i a)
    | .left=>pushExpr false tr.write i a
    | .right=>popExpr false i a

theorem layerExpr_action {n B:Nat} (tm:TM n) (f:Field n B) :
    layerExpr tm f=dispatchExpr tm f (typedAction f) := by cases f <;> rfl

theorem rawAction_exact {n B:Nat} (f:Field n B) (q:Fin n) (s:Symbol) (tr:Transition n):
    rawAction (u B) (fieldToken f) (rawTransition q s tr)=renameExpr fieldToken (typedAction f tr) := by
  cases f with
  | state i=>simp [rawAction,fieldToken,rawTransition,typedAction,renameExpr,u_inj]
  | head a=>cases hm:tr.move <;> simp [hm,rawAction,fieldToken,rawTransition,typedAction,renameExpr,rawFront_exact] <;> exact rawFront_exact (n:=n) (B:=B) _ _
  | left i a=>cases hm:tr.move <;> simp [hm,rawAction,fieldToken,rawTransition,typedAction,renameExpr,rawPop_exact,rawPush_exact] <;> first | exact rawPop_exact (n:=n) (B:=B) _ _ _ | exact rawPush_exact (n:=n) (B:=B) _ _ _ _
  | right i a=>cases hm:tr.move <;> simp [hm,rawAction,fieldToken,rawTransition,typedAction,renameExpr,rawPop_exact,rawPush_exact] <;> first | exact rawPop_exact (n:=n) (B:=B) _ _ _ | exact rawPush_exact (n:=n) (B:=B) _ _ _ _

def rawHalt (n:U):Expr RawField := .or (.var (.state n)) (.var (.state (()::n)))
def rawTerm (B:U) (f:RawField) (tr:RawTransition):Expr RawField :=
  .and (.and (.var (.state tr.src)) (.var (.head tr.read))) (rawAction B f tr)

/-- Actual transition-table scan constructs OR spine of bounded local
expressions and its measured copy cost. Width W pays for every unary record
in one transition term (at most nine nodes); no circuit evaluation. -/
structure LayerRun where
  expr:Expr RawField
  ticks:Nat

def rawTerms (B:U) (f:RawField) (W:U):List RawTransition→LayerRun
  | []=>⟨.constant false,1⟩
  | tr::ts=>let r:=rawTerms B f W ts
            ⟨.or (rawTerm B f tr) r.expr,r.ticks+20*(W.length+1)⟩

theorem rawTerms_exact (B:U) (f:RawField) (W:U) (ts:List RawTransition):
    (rawTerms B f W ts).expr=disjoin (ts.map (rawTerm B f)) := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>simp [rawTerms,disjoin,ih]

theorem rawTerms_cost (B:U) (f:RawField) (W:U) (ts:List RawTransition):
    (rawTerms B f W ts).ticks=1+ts.length*(20*(W.length+1)) := by
  induction ts with
  | nil=>simp [rawTerms]
  | cons t ts ih=>simp [rawTerms,ih,Nat.add_mul];omega

theorem rename_disjoin {α β:Type} (f:α→β) (es:List (Expr α)):
    renameExpr f (disjoin es)=disjoin (es.map (renameExpr f)) := by
  induction es <;> simp [disjoin,renameExpr, *]

def emitLayer (n B:U) (ts:List RawTransition) (f:RawField):LayerRun :=
  let W:=n++B++u 5
  let t:=rawTerms B f W ts
  ⟨.or (.and (rawHalt n) (.var f)) (.and (.neg (rawHalt n)) t.expr),
    t.ticks+20*(W.length+1)⟩

theorem emitLayer_exact {n B:Nat} (tm:TM n) (f:Field n B):
    (emitLayer (u n) (u B) (rawTransitionTable tm) (fieldToken f)).expr=
      renameExpr fieldToken (layerExpr tm f) := by
  rw [layerExpr_action]
  simp only [emitLayer,rawTerms_exact,dispatchExpr,renameExpr,rename_disjoin,rawHalt,haltExpr,fieldToken]
  congr 1
  congr 1
  congr 1
  unfold rawTransitionTable transitionExpr
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  congr 1
  funext q
  congr 1
  funext s
  simp only [rawTerm,rawTransition,renameExpr,fieldToken]
  congr 1
  exact rawAction_exact f q s (tm.transition q s)

theorem emitLayer_cost {n B:Nat} (tm:TM n) (f:RawField):
    (emitLayer (u n) (u B) (rawTransitionTable tm) f).ticks=
      1+(4*n+1)*20*(n+B+6) := by
  simp [emitLayer,rawTerms_cost,rawTransitionTable_length,u_append,u,List.length_append,List.length_replicate,
    Nat.add_mul,Nat.mul_assoc]
  ring

end ATG.PaperIVCompiler1090
