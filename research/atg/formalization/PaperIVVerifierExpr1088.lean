import PaperIVVerifierBoolean1088

/-! A concrete finite Boolean expression network, whose leaves address
one-hot fields in the previous tableau row. Each row transition is an
expression forest, not a repeated substitution into all earlier rows.
The gate constructor uses the actual finite transition table. -/
namespace ATG.PaperIVVerifier1088
open PNP.TM

inductive Field (n B:Nat) where
  | state : Fin (n+2) → Field n B
  | head : Symbol → Field n B
  | left : Fin (B+1) → Option Symbol → Field n B
  | right : Fin (B+1) → Option Symbol → Field n B

def fieldBit {n B:Nat} (R:BoolRow n B) : Field n B→Bool
  | .state q=>R.state q
  | .head s=>R.head s
  | .left i s=>R.left i s
  | .right i s=>R.right i s

def fields (n B:Nat):List (Field n B) :=
  ((List.finRange (n+2)).map Field.state) ++ alphabet.map Field.head ++
    ((List.finRange (B+1)).flatMap (fun i=>optionalAlphabet.map (Field.left i))) ++
    ((List.finRange (B+1)).flatMap (fun i=>optionalAlphabet.map (Field.right i)))

theorem fields_length (n B:Nat) : (fields n B).length=n+6+10*(B+1) := by
  simp [fields,alphabet,optionalAlphabet,List.length_flatMap]
  omega

theorem field_mem (n B:Nat) (f:Field n B) : f∈fields n B := by
  cases f with
  | state t=>simp [fields,List.mem_finRange]
  | head a=>simp [fields,symbol_mem a]
  | left i a=>
    have h : Field.left (n:=n) i a∈(List.finRange (B+1)).flatMap (fun j=>optionalAlphabet.map (Field.left j)) :=
      List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨a,optional_mem a,rfl⟩⟩
    exact List.mem_append_left _ (List.mem_append_right _ h)
  | right i a=>
    have h : Field.right (n:=n) i a∈(List.finRange (B+1)).flatMap (fun j=>optionalAlphabet.map (Field.right j)) :=
      List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨a,optional_mem a,rfl⟩⟩
    exact List.mem_append_right _ h

inductive Expr (α:Type) where
  | constant : Bool→Expr α
  | var : α→Expr α
  | neg : Expr α→Expr α
  | and : Expr α→Expr α→Expr α
  | or : Expr α→Expr α→Expr α

def Expr.eval {α:Type} (a:α→Bool) : Expr α→Bool
  | .constant b=>b
  | .var v=>a v
  | .neg f=>!(f.eval a)
  | .and f g=>f.eval a && g.eval a
  | .or f g=>f.eval a || g.eval a

def Expr.size {α:Type} : Expr α→Nat
  | .constant _=>1
  | .var _=>1
  | .neg f=>1+f.size
  | .and f g=>1+f.size+g.size
  | .or f g=>1+f.size+g.size

def disjoin {α:Type} : List (Expr α)→Expr α
  | []=>.constant false
  | e::es=>.or e (disjoin es)

theorem disjoin_eval {α:Type} (a:α→Bool) (es:List (Expr α)) :
    (disjoin es).eval a=es.any (Expr.eval a) := by
  induction es with
  | nil=>rfl
  | cons e es ih=>simp [disjoin,Expr.eval,ih]

theorem disjoin_size {α:Type} (es:List (Expr α)) (N:Nat)
    (h:∀ e∈es,e.size≤N) : (disjoin es).size≤1+es.length*(N+1) := by
  induction es with
  | nil=>simp [disjoin,Expr.size]
  | cons e es ih=>
    have he:=h e (List.mem_cons_self)
    have ht:=ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
    simp only [disjoin,Expr.size,List.length_cons,Nat.add_mul,one_mul]
    omega

def haltExpr (n B:Nat):Expr (Field n B) :=
  .or (.var (.state ⟨n,by omega⟩)) (.var (.state ⟨n+1,by omega⟩))

def transitionExpr {n B:Nat} (tm:TM n) (act:Transition n→Expr (Field n B)) :
    List (Expr (Field n B)) :=
  (List.finRange n).flatMap (fun q=>alphabet.map (fun s=>
    .and (.and (.var (.state ⟨q.val,by omega⟩)) (.var (.head s))) (act (tm.transition q s))))

def dispatchExpr {n B:Nat} (tm:TM n) (f:Field n B) (act:Transition n→Expr (Field n B)) : Expr (Field n B) :=
  .or (.and (haltExpr n B) (.var f)) (.and (.neg (haltExpr n B)) (disjoin (transitionExpr tm act)))

theorem dispatch_expr_eval {n B:Nat} (tm:TM n) (R:BoolRow n B) (f:Field n B)
    (act:Transition n→Expr (Field n B)) :
    (dispatchExpr tm f act).eval (fieldBit R)=dispatch tm R (fieldBit R f) (fun tr=>(act tr).eval (fieldBit R)) := by
  simp only [dispatchExpr,Expr.eval,haltExpr,fieldBit,disjoin_eval,transitionExpr,List.any_flatMap,List.any_map,runningFlag,dispatch,haltedFlag]
  cases hh:R.state ⟨n,by omega⟩ <;> cases hh':R.state ⟨n+1,by omega⟩ <;> simp [hh,hh',Expr.eval,fieldBit,Function.comp_def]

def frontExpr {n B:Nat} (left:Bool) (s:Symbol) : Expr (Field n B) :=
  let p:=if left then Field.left (n:=n) (B:=B) else Field.right
  .or (.var (p 0 (some s))) (.and (.constant (decide (s=Symbol.blank))) (.var (p 0 none)))
def popExpr {n B:Nat} (left:Bool) (i:Fin (B+1)) (a:Option Symbol) : Expr (Field n B) :=
  let p:=if left then Field.left (n:=n) (B:=B) else Field.right
  if h:i.val+1<B+1 then .var (p ⟨i.val+1,h⟩ a) else .constant (decide (a=none))
def pushExpr {n B:Nat} (left:Bool) (s:Symbol) (i:Fin (B+1)) (a:Option Symbol) : Expr (Field n B) :=
  let p:=if left then Field.left (n:=n) (B:=B) else Field.right
  if i.val=0 then .constant (decide (a=some s)) else .var (p ⟨i.val-1,by omega⟩ a)

theorem front_expr_eval {n B:Nat} (R:BoolRow n B) (left:Bool) (s:Symbol) :
    (frontExpr left s).eval (fieldBit R)=frontBit (if left then R.left else R.right) s := by
  cases left <;> simp [frontExpr,frontBit,Expr.eval,fieldBit]
theorem pop_expr_eval {n B:Nat} (R:BoolRow n B) (left:Bool) (i:Fin (B+1)) (a:Option Symbol) :
    (popExpr left i a).eval (fieldBit R)=popBit (if left then R.left else R.right) i a := by
  by_cases h:i.val+1<B+1 <;> cases left <;> simp [popExpr,popBit,h,Expr.eval,fieldBit]
theorem push_expr_eval {n B:Nat} (R:BoolRow n B) (left:Bool) (s:Symbol) (i:Fin (B+1)) (a:Option Symbol) :
    (pushExpr left s i a).eval (fieldBit R)=pushBit s (if left then R.left else R.right) i a := by
  by_cases h:i.val=0 <;> cases left <;> simp [pushExpr,pushBit,h,Expr.eval,fieldBit]

def layerExpr {n B:Nat} (tm:TM n) : Field n B→Expr (Field n B)
  | .state t=>dispatchExpr tm (.state t) (fun tr=>.constant (decide (t.val=stateCode tr.nextState)))
  | .head s=>dispatchExpr tm (.head s) (fun tr=>match tr.move with
      | .stay=>.constant (decide (s=tr.write))
      | .left=>frontExpr true s
      | .right=>frontExpr false s)
  | .left i a=>dispatchExpr tm (.left i a) (fun tr=>match tr.move with
      | .stay=>.var (.left i a)
      | .left=>popExpr true i a
      | .right=>pushExpr true tr.write i a)
  | .right i a=>dispatchExpr tm (.right i a) (fun tr=>match tr.move with
      | .stay=>.var (.right i a)
      | .left=>pushExpr false tr.write i a
      | .right=>popExpr false i a)

theorem layer_expr_exact {n B:Nat} (tm:TM n) (R:BoolRow n B) (f:Field n B) :
    (layerExpr tm f).eval (fieldBit R)=fieldBit (advanceBits tm R) f := by
  cases f <;> simp only [layerExpr,dispatch_expr_eval,advanceBits,fieldBit]
  all_goals congr 1
  all_goals funext tr <;> cases tr.move <;> simp [Expr.eval,fieldBit,front_expr_eval,pop_expr_eval,push_expr_eval]

end ATG.PaperIVVerifier1088
