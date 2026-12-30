import InitSelector2453
namespace ATG.PaperII.LocalSelectors2453
open PNP.TM PNP.Strings PNP.Complexity G2444 G2436 ATG.C2438 ATG.C2430
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
open ATG.PaperII.TMLocal2445
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

inductive E (n : Nat)
 | term : Term n → E n
 | num : Nat → E n
 | add : E n → E n → E n
 | sub : E n → E n → E n
 | mul : E n → E n → E n
 | div : E n → E n → E n
 | mod : E n → E n → E n
 | lt : E n → E n → E n
 | eq : E n → E n → E n
 | ite : E n → E n → E n → E n

def E.compile {n} : E n→Term n
 | .term t=>t
 | .num a=>numTerm a
 | .add a b=>ATG.BinaryPVBaseAxioms.add a.compile b.compile
 | .sub a b=>subTerm a.compile b.compile
 | .mul a b=>ATG.BinaryPVBaseAxioms.mul a.compile b.compile
 | .div a b=>divTerm a.compile b.compile
 | .mod a b=>modTerm a.compile b.compile
 | .lt a b=>ltT a.compile b.compile
 | .eq a b=>eqT a.compile b.compile
 | .ite a b c=>chooseT a.compile b.compile c.compile

def E.val {n} (x : Args n) : E n→Nat
 | .term t=>evalTerm t x
 | .num a=>a
 | .add a b=>a.val x+b.val x
 | .sub a b=>a.val x-b.val x
 | .mul a b=>a.val x*b.val x
 | .div a b=>a.val x/b.val x
 | .mod a b=>a.val x%b.val x
 | .lt a b=>if a.val x<b.val x then 1 else 0
 | .eq a b=>if a.val x=b.val x then 1 else 0
 | .ite a b c=>if a.val x=0 then c.val x else b.val x

theorem E.exact {n} (x:Args n) (e:E n) : evalTerm e.compile x=e.val x := by
 induction e <;> simp only [E.compile,E.val]
 case num => rw [numTerm_exact]
 case add a b ha hb => change evalTerm a.compile x+evalTerm b.compile x=_;rw [ha,hb]
 case sub a b ha hb => rw [subTerm_exact,ha,hb]
 case mul a b ha hb => change evalTerm a.compile x*evalTerm b.compile x=_;rw [ha,hb]
 case div a b ha hb => rw [divTerm_exact,ha,hb]
 case mod a b ha hb => rw [modTerm_exact,ha,hb]
 case lt a b ha hb => rw [lt_exact,ha,hb];simp [boolNum_if]
 case eq a b ha hb => rw [eqT_value,ha,hb]
 case ite a b c ha hb hc => rw [chooseTerm_exact,ha,hb,hc]

def E.truth {n} (b:Bool):E n:=.num b.toNat
def E.and {n} (a b:E n):E n:=.ite a b (.num 0)
def E.or {n} (a b:E n):E n:=.ite a (.num 1) b
def E.not {n} (a:E n):E n:=.ite a (.num 0) (.num 1)

def rb {n} (k:Nat) (B:E n):E n:=.add (.num (k+6)) (.mul (.num 4) B)
def lb {n} (k:Nat) : E n := .num (k+6)
def stackLeft {n} (k:Nat) (B f:E n):E n:=E.and (E.not (.lt f (lb k))) (.lt f (rb k B))
def stackRight {n} (k:Nat) (B f:E n):E n:=E.not (.lt f (rb k B))
def offset {n} (k:Nat) (B f:E n):E n:=.ite (stackLeft k B f) (.sub f (lb k)) (.sub f (rb k B))
def index {n} (k:Nat) (B f:E n):E n:=.div (offset k B f) (.num 4)
def symbol {n} (k:Nat) (B f:E n):E n:=.mod (offset k B f) (.num 4)

theorem stackLeft_val {n} (x:Args n) (k:Nat) (B f:E n):
 (stackLeft k B f).val x=(inLeft k (B.val x) (f.val x)).toNat := by
 simp [stackLeft,E.and,E.not,E.val,lb,rb,inLeft,rightBase]
 by_cases ha:f.val x<k+6 <;>by_cases hb:f.val x<k+6+4*B.val x <;>simp [ha,hb,show (k+6≤f.val x) ↔ ¬f.val x<k+6 by omega]

theorem stackRight_val {n} (x:Args n) (k:Nat) (B f:E n):
 (stackRight k B f).val x=(inRight k (B.val x) (f.val x)).toNat := by
 simp [stackRight,E.not,E.val,rb,inRight,rightBase]
 by_cases ha:f.val x<k+6+4*B.val x <;>simp [ha,show (k+6+4*B.val x≤f.val x) ↔ ¬f.val x<k+6+4*B.val x by omega]

theorem index_val {n} (x:Args n) (k:Nat) (B f:E n):
 (index k B f).val x=stackIndex k (B.val x) (f.val x) := by
 unfold index offset
 simp only [E.val,stackLeft_val]
 cases h:inLeft k (B.val x) (f.val x) <;>simp [h,E.val,stackIndex,lb,rb,leftBase,rightBase]

theorem symbol_val {n} (x:Args n) (k:Nat) (B f:E n):
 (symbol k B f).val x=stackSymbol k (B.val x) (f.val x) := by
 unfold symbol offset
 simp only [E.val,stackLeft_val]
 cases h:inLeft k (B.val x) (f.val x) <;>simp [h,E.val,stackSymbol,lb,rb,leftBase,rightBase]

def addrExpr {n} (k j:Nat) (B f:E n):E n :=
 if j<k+6 then .num j
 else if j=k+6 then f
 else if j<k+11 then .num (k+6+(j-(k+7)))
 else if j<k+15 then .add (rb k B) (.num (j-(k+11)))
 else if j=k+15 then
   .ite (E.and (E.or (stackLeft k B f) (stackRight k B f)) (.lt (.add (index k B f) (.num 1)) B))
     (.add f (.num 4)) (.num 0)
 else .ite (E.and (E.or (stackLeft k B f) (stackRight k B f)) (.lt (.num 0) (index k B f)))
     (.sub f (.num 4)) (.num 0)

theorem addrExpr_val {n} (x:Args n) (k j:Nat) (B f:E n):
 (addrExpr k j B f).val x=localAddress k (B.val x) (f.val x) j := by
 unfold addrExpr localAddress
 by_cases h1:j<k+6
 · simp [h1,E.val]
 · simp only [h1,if_false]
   by_cases h2:j=k+6
   · simp [h2]
   · simp only [h2,if_false]
     by_cases h3:j<k+11
     · simp [h3,E.val,leftBase]
     · simp only [h3,if_false]
       by_cases h4:j<k+15
       · simp [h4,E.val,rb,rightBase]
       · simp only [h4,if_false]
         split <;>simp only [E.and,E.or,E.val,index_val,stackLeft_val,stackRight_val]
         all_goals
          cases a:inLeft k (B.val x) (f.val x) <;>cases b:inRight k (B.val x) (f.val x) <;>simp [a,b] <;>split <;>simp_all

def localPortTerm {n} (k j:Nat) (B f:Term n):Term n := (addrExpr k j (.term B) (.term f)).compile

theorem localPortTerm_exact {n} (k j:Nat) (B f:Term n) (x:Args n):
 evalTerm (localPortTerm k j B f) x=localAddress k (evalTerm B x) (evalTerm f x) j :=
 (E.exact x _).trans (addrExpr_val x _ _ _ _)

def actionExpr {n k} (B f:E n) (b:Fin (portCount k)→Bool) (tr:Transition k):E n :=
 let s:=symbol k B f
 let i:=index k B f
 let pop := E.ite (.lt (.add i (.num 1)) B) (E.truth (popBit b)) (.eq s (.num 0))
 let push := E.ite (.eq i (.num 0)) (.eq s (.num (sym tr.write))) (E.truth (pushBit b))
 let stk:=E.ite (stackLeft k B f)
    (match tr.move with | .stay=>E.truth (oldBit b) | .left=>pop | .right=>push)
    (match tr.move with | .stay=>E.truth (oldBit b) | .left=>push | .right=>pop)
 let head:= match tr.move with
   | .stay => E.eq (.num (sym tr.write)) (.sub f (.num (k+2)))
   | .left => (List.range 4).foldr (fun j e=>E.ite (.eq (.sub f (.num (k+2))) (.num j)) (E.truth (getP b (k+7+j))) e) (.num 0)
   | .right => (List.range 4).foldr (fun j e=>E.ite (.eq (.sub f (.num (k+2))) (.num j)) (E.truth (getP b (k+11+j))) e) (.num 0)
 E.ite (.lt f (.num (k+2))) (.eq (.num (stateNum tr.nextState)) f)
   (E.ite (.lt f (.num (k+6))) head stk)

#print axioms localPortTerm_exact
theorem actionExpr_val {n k B} (x:Args n) (B' f':E n) (f:Fin (fieldCount k B))
 (hB:B'.val x=B) (hf:f'.val x=f.val) (b:Fin (portCount k)→Bool) (tr:Transition k):
 (actionExpr B' f' b tr).val x=(localAction f b tr).toNat := by
 unfold actionExpr localAction
 simp only [E.val,hB,hf]
 by_cases h:f.val<k+2
 · simp only [h,if_true,one_ne_zero,if_false]
   by_cases he:stateNum tr.nextState=f.val <;>simp [he]
 · simp only [h,if_false,zero_ne_one,if_true]
   by_cases hh:f.val<k+6
   · simp only [hh,if_true,one_ne_zero,if_false]
     have hj:f.val-(k+2)<4:=by omega
     have hj':f.val-(k+2)=0 ∨ f.val-(k+2)=1 ∨ f.val-(k+2)=2 ∨ f.val-(k+2)=3:=by omega
     cases hm:tr.move
     · simp only [E.val,hm,E.truth,List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,List.range_zero,hf]
       rcases hj' with h0|h0|h0|h0 <;>simp [h0,E.val,E.truth,hf]
     · simp only [E.val,hm,E.truth,List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,List.range_zero,hf]
       rcases hj' with h0|h0|h0|h0 <;>simp [h0,E.val,E.truth,hf]
     · simp only [hm,E.val,hf]
       by_cases he:sym tr.write=f.val-(k+2) <;>simp [he]
   · simp only [hh,if_false,if_true,zero_ne_one]
     simp only [stackLeft_val,index_val,symbol_val,hB,hf]
     cases hc:inLeft k B f.val <;>cases hm:tr.move <;>
       simp [hc,hm,E.val,E.truth,index_val,symbol_val,hB,hf] <;>
       try (split <;>simp_all)
     all_goals
      split <;>simp_all
     all_goals
      rw [show decide (stackIndex k B f.val+1<B)=false from decide_eq_false (by omega)]
      simp

def localExpr {n k} (tm:TM k) (B f:E n) (b:Fin (portCount k)→Bool):E n :=
 if getP b k || getP b (k+1) then E.truth (oldBit b)
 else (List.finRange k).foldr (fun q e=>
   ([Symbol.blank,.zero,.one,.mark]:List Symbol).foldr (fun s e'=>
     if getP b q.val && getP b (k+2+sym s) then E.or (actionExpr B f b (tm.transition q s)) e' else e') e) (.num 0)

theorem fold_output {n k B} (x:Args n) (B' f':E n) (f:Fin (fieldCount k B))
 (hB:B'.val x=B) (hf:f'.val x=f.val) (b:Fin (portCount k)→Bool) (tm:TM k)
 (q:Fin k) (ss:List Symbol) (z:E n) (v:Bool) (hz:z.val x=v.toNat):
 ((ss.foldr (fun s e'=>if getP b q.val && getP b (k+2+sym s) then E.or (actionExpr B' f' b (tm.transition q s)) e' else e') z):E n).val x=
 ((ss.any (fun s=>getP b q.val && getP b (k+2+sym s) && localAction f b (tm.transition q s))) || v).toNat := by
 induction ss with
 | nil=>simpa
 | cons s ss ih=>
   simp only [List.foldr_cons,List.any_cons]
   cases h:(getP b q.val && getP b (k+2+sym s))
   · rw [if_neg (by decide)]
     simpa only [Bool.false_and,Bool.false_or] using ih
   · rw [if_pos rfl]
     simp only [Bool.true_and]
     change (if (actionExpr B' f' b (tm.transition q s)).val x=0 then _ else 1)=_
     rw [actionExpr_val x _ _ f hB hf]
     rw [ih]
     cases ha:localAction f b (tm.transition q s) <;>rfl

theorem localExpr_val {n k B} (x:Args n) (B' f':E n) (f:Fin (fieldCount k B))
 (hB:B'.val x=B) (hf:f'.val x=f.val) (b:Fin (portCount k)→Bool) (tm:TM k):
 (localExpr tm B' f' b).val x=(localBit tm f b).toNat := by
 unfold localExpr localBit
 split
 · rfl
 · generalize List.finRange k=qs
   induction qs with
   | nil=>rfl
   | cons q qs ih=>
     simp only [List.foldr_cons,List.any_cons]
     exact fold_output x _ _ f hB hf b tm q [Symbol.blank,.zero,.one,.mark] _ _ ih

def localBitTerm {n k} (tm:TM k) (B f:Term n) (b:Fin (portCount k)→Bool):Term n :=
 (localExpr tm (.term B) (.term f) b).compile

theorem localBitTerm_exact {n k B} (tm:TM k) (B' f':Term n) (x:Args n)
 (f:Fin (fieldCount k B)) (hB:evalTerm B' x=B) (hf:evalTerm f' x=f.val)
 (b:Fin (portCount k)→Bool):
 evalTerm (localBitTerm tm B' f' b) x=(localBit tm f b).toNat :=
 (E.exact x _).trans (localExpr_val x (.term B') (.term f') f hB hf b tm)

#print axioms actionExpr_val
#print axioms localBitTerm_exact
end
end ATG.PaperII.LocalSelectors2453
