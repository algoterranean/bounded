import NativeVerifier2430
import BinaryPVCompare
import PNP.TM.Execution
namespace ATG.C2438
open ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration
open PNP.TM
set_option maxHeartbeats 1600000

def sym : Symbol→Nat
  | .blank=>0
  | .zero=>1
  | .one=>2
  | .mark=>3
theorem sym_lt (s:Symbol):sym s<4 := by cases s <;>decide
theorem sym_inj : Function.Injective sym := by intro a b;cases a <;> cases b <;> simp [sym]
def stack : List Symbol→Nat
  | []=>0
  | a::as=>sym a+4*stack as

theorem stack_pop (as:List Symbol):
    stack as / 4=stack (as.drop 1) := by
  cases as with
  | nil=>rfl
  | cons a as=>
    simp only [stack,List.drop_succ_cons,List.drop_zero]
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (sym_lt a),Nat.zero_add]
theorem stack_top (as:List Symbol):
    stack as % 4=sym (as.headD .blank) := by
  cases as with
  | nil=>rfl
  | cons a as=>
    simp only [stack,List.headD_cons]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (sym_lt a)]

def stateNum {n:Nat}:MachineState n→Nat
  | .running q=>q.val
  | .halted .accept=>n
  | .halted .reject=>n+1

def enc {n:Nat}(c:Config n):Args 4 :=
  ![stateNum c.state,sym c.tape.head,stack c.tape.left,stack c.tape.right]

theorem enc_action {n:Nat}(c:Config n)(a:Transition n):
  enc ({state:=a.nextState,tape:=applyMove (c.tape.write a.write) a.move}:Config n) =
  match a.move with
  | .stay=>![stateNum a.nextState,sym a.write,stack c.tape.left,stack c.tape.right]
  | .left=>![stateNum a.nextState,stack c.tape.left%4,stack c.tape.left/4,sym a.write+4*stack c.tape.right]
  | .right=>![stateNum a.nextState,stack c.tape.right%4,sym a.write+4*stack c.tape.left,stack c.tape.right/4] := by
  rcases c with ⟨q,⟨L,H,R⟩⟩
  rcases a with ⟨q',w,d⟩
  cases d
  · cases L with
    | nil=>simp [enc,applyMove,Tape.write,Tape.moveLeft,stack,sym]
    | cons l ls=>
      change (![stateNum q',sym l,stack ls,sym w+4*stack R]:Args 4) =
          ![stateNum q',stack (l::ls)%4,stack (l::ls)/4,sym w+4*stack R]
      rw [stack_top,stack_pop]
      rfl
  · cases R with
    | nil=>simp [enc,applyMove,Tape.write,Tape.moveRight,stack,sym]
    | cons r rs=>
      change (![stateNum q',sym r,sym w+4*stack L,stack rs]:Args 4) =
          ![stateNum q',stack (r::rs)%4,sym w+4*stack L,stack (r::rs)/4]
      rw [stack_top,stack_pop]
      rfl
  · rfl

def num {n:Nat}:Nat→Term n
  | 0=>z
  | k+1=>succ (num k)
theorem num_exact {n:Nat}(k:Nat)(x:Args n):evalTerm (num k) x=k := by
  induction k with
  | zero=>rfl
  | succ k ih=>change evalTerm (num k) x+1=k+1; rw [ih]
def popT {n:Nat}(a:Term n):Term n:=ms a (num 2)
def topT {n:Nat}(a:Term n):Term n:=lowT (num 2) a
def pushT {n:Nat}(d a:Term n):Term n:=add d (mul (num 4) a)
theorem popT_exact {n:Nat}(a:Term n)(x:Args n):
  evalTerm (popT a) x=evalTerm a x/4 := by
  change evalTerm a x/2^(evalTerm (num 2) x)=_
  rw [num_exact];rfl
theorem topT_exact {n:Nat}(a:Term n)(x:Args n):
  evalTerm (topT a) x=evalTerm a x%4 := by
  rw [topT,lowT_exact,num_exact,show Nat.size 2=2 from (@Nat.size_pow 1)];rfl
theorem pushT_exact {n:Nat}(d a:Term n)(x:Args n):
  evalTerm (pushT d a) x=evalTerm d x+4*evalTerm a x := by
  change evalTerm d x+evalTerm (num 4) x*evalTerm a x=_
  rw [num_exact]

def row {n:Nat}(a:Transition n):Fin 4→Term 4 :=
  let st:=num (stateNum a.nextState)
  let w:=num (sym a.write)
  let l:Term 4:=.var 2
  let r:Term 4:=.var 3
  match a.move with
  | .stay=>![st,w,l,r]
  | .left=>![st,topT l,popT l,pushT w r]
  | .right=>![st,topT r,pushT w l,popT r]

theorem row_exact {n:Nat}(c:Config n)(a:Transition n):
  (fun j=>evalTerm (row a j) (enc c))=
    enc ({state:=a.nextState,tape:=applyMove (c.tape.write a.write) a.move}:Config n) := by
  rw [enc_action]
  rcases a with ⟨q',w,d⟩
  have inds (j:Fin 4): j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  cases d <;> funext j <;> rcases inds j with h|h|h|h <;> subst j <;>
    simp [row,num_exact,topT_exact,popT_exact,pushT_exact,enc,evalTerm]

#print axioms enc_action
#print axioms row_exact

theorem eqT_value {n:Nat}(a b:Term n)(x:Args n):
    evalTerm (eqT a b) x=if evalTerm a x=evalTerm b x then 1 else 0 := by
  change evalCode eqCode _=_
  rw [eval_vec2,eq_exact]
theorem chooseT_value {n:Nat}(a b c:Term n)(x:Args n):
    evalTerm (chooseT a b c) x=if evalTerm a x=0 then evalTerm c x else evalTerm b x := by
  change evalCode chooseCode _=_
  rw [eval_vec3,choose_exact]

abbrev Key (n:Nat):=Fin n×Symbol
def hits {n:Nat}(k:Key n)(x:Args 4):Prop:=x 0=k.1.val ∧ x 1=sym k.2
local instance hits_dec {n:Nat}(k:Key n)(x:Args 4):Decidable (hits k x):=inferInstanceAs (Decidable (_ ∧ _))
def keyTest {n:Nat}(k:Key n):Term 4 :=
  mul (eqT (.var 0) (num k.1.val)) (eqT (.var 1) (num (sym k.2)))
theorem keyTest_exact {n:Nat}(k:Key n)(x:Args 4):
    evalTerm (keyTest k) x=if hits k x then 1 else 0 := by
  change evalTerm (eqT (.var 0) (num k.1.val)) x *
    evalTerm (eqT (.var 1) (num (sym k.2))) x =_
  rw [eqT_value,eqT_value,num_exact,num_exact]
  by_cases h0:x 0=k.1.val <;> by_cases h1:x 1=sym k.2 <;> simp [hits,h0,h1,evalTerm]
theorem hits_unique {n:Nat}{a b:Key n}{x:Args 4}(ha:hits a x)(hb:hits b x):a=b :=
  Prod.ext (Fin.ext (ha.1.symm.trans hb.1)) (sym_inj (ha.2.symm.trans hb.2))

def keys (n:Nat):List (Key n):=(List.finRange n).flatMap (fun q=>[.blank,.zero,.one,.mark].map (fun s=>(q,s)))
theorem keys_mem {n:Nat}(k:Key n):k∈keys n := by
  rcases k with ⟨q,s⟩
  apply List.mem_flatMap.mpr
  refine ⟨q,by simp,?_⟩
  cases s <;> simp

def dispatch {n:Nat}(tm:TM n)(i:Fin 4):List (Key n)→Term 4
  | []=>.var i
  | k::ks=>chooseT (keyTest k) (row (tm.transition k.1 k.2) i) (dispatch tm i ks)
theorem dispatch_hit {n:Nat}(tm:TM n)(i:Fin 4)(ks:List (Key n))(x:Args 4)(k:Key n)
    (hm:k∈ks)(hh:hits k x):
    evalTerm (dispatch tm i ks) x=evalTerm (row (tm.transition k.1 k.2) i) x := by
  induction ks with
  | nil=>simp at hm
  | cons a as ih=>
    rw [dispatch,chooseT_value,keyTest_exact]
    by_cases h:hits a x
    · have he:=hits_unique h hh
      subst a
      simp [hh]
    · have hne:a≠k := fun ha=>h (ha ▸ hh)
      have hm':k∈as:=by simpa [List.mem_cons,Ne.symm hne] using hm
      simp only [h,if_false]
      exact ih hm'

theorem dispatch_miss {n:Nat}(tm:TM n)(i:Fin 4)(ks:List (Key n))(x:Args 4)
    (hh:∀ k∈ks,¬hits k x):evalTerm (dispatch tm i ks) x=x i := by
  induction ks with
  | nil=>rfl
  | cons a as ih=>
    rw [dispatch,chooseT_value,keyTest_exact,if_neg (hh a (by simp)),if_pos rfl]
    exact ih (fun k hk=>hh k (by simp [hk]))

def stepTerm {n:Nat}(tm:TM n)(i:Fin 4):Term 4:=dispatch tm i (keys n)
theorem stepTerm_exact {n:Nat}(tm:TM n)(c:Config n):
    (fun i=>evalTerm (stepTerm tm i) (enc c))=enc (step tm c) := by
  rcases c with ⟨q,t⟩
  cases q with
  | running q=>
    let k:Key n:=(q,t.head)
    have hh:hits k (enc ⟨.running q,t⟩):=⟨rfl,rfl⟩
    have hr:=row_exact (⟨.running q,t⟩:Config n) (tm.transition q t.head)
    funext i
    rw [stepTerm,dispatch_hit tm i _ _ k (keys_mem k) hh]
    exact congrFun hr i
  | halted q=>
    funext i
    rw [stepTerm,dispatch_miss]
    · rfl
    · intro k _ h
      have h0:=h.1
      have hb:k.1.val<n:=k.1.isLt
      cases q <;> simp [enc,stateNum] at h0 <;> omega

#print axioms dispatch_hit
#print axioms stepTerm_exact

/-- Packed state and both tape stacks with an external, fixed bit clock. -/
def pack (c:Nat)(x:Args 4):Nat :=
  x 2 + 2^c.size*(x 3 + 2^c.size*(x 1+4*x 0))
def unpack (c w:Nat):Args 4 :=
  ![w/2^c.size/2^c.size/4,
    w/2^c.size/2^c.size%4,w%2^c.size,w/2^c.size%2^c.size]

theorem fin4_cases (j:Fin 4):j=0∨j=1∨j=2∨j=3 := by omega

theorem unpack_pack (c:Nat)(x:Args 4)(hL:x 2<2^c.size)(hR:x 3<2^c.size)(hH:x 1<4):
    unpack c (pack c x)=x := by
  have Bpos:0<2^c.size:=Nat.pow_pos (by decide)
  have hL0:x 2/2^c.size=0 := Nat.div_eq_of_lt hL
  have hR0:x 3/2^c.size=0 := Nat.div_eq_of_lt hR
  have hH0:x 1/4=0 := Nat.div_eq_of_lt hH
  have hd:pack c x/2^c.size=x 3+2^c.size*(x 1+4*x 0) := by
    rw [pack,Nat.add_mul_div_left _ _ Bpos,hL0,Nat.zero_add]
  have hm:pack c x%2^c.size=x 2 := by
    rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hL]
  have hdd:pack c x/2^c.size/2^c.size=x 1+4*x 0 := by
    rw [hd,Nat.add_mul_div_left _ _ Bpos,hR0,Nat.zero_add]
  have hdm:pack c x/2^c.size%2^c.size=x 3 := by
    rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hR]
  have hddd:pack c x/2^c.size/2^c.size/4=x 0 := by
    rw [hdd,Nat.add_mul_div_left _ _ (by decide),hH0,Nat.zero_add]
  have hddm:pack c x/2^c.size/2^c.size%4=x 1 := by
    rw [hdd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hH]
  unfold unpack
  rw [hddd,hddm,hm,hdm]
  funext j
  have inds:=fin4_cases j
  rcases inds with h|h|h|h <;> subst j <;> rfl

def splitT {n:Nat}(c w:Term n):Fin 4→Term n :=
  let wh:=hiT c w
  let whh:=hiT c wh
  ![popT whh,topT whh,lowT c w,lowT c wh]
theorem splitT_exact {n:Nat}(c w:Term n)(x:Args n):
    (fun i=>evalTerm (splitT c w i) x)=unpack (evalTerm c x) (evalTerm w x) := by
  funext i
  have inds:=fin4_cases i
  rcases inds with h|h|h|h <;> subst i <;> simp [splitT,unpack,popT_exact,topT_exact,lowT_exact,hiT_exact]
def packT {n:Nat}(c:Term n)(v:Fin 4→Term n):Term n :=
  add (v 2) (mul (sh c one)
    (add (v 3) (mul (sh c one) (pushT (v 1) (v 0)))))
theorem packT_exact {n:Nat}(c:Term n)(v:Fin 4→Term n)(x:Args n):
    evalTerm (packT c v) x=pack (evalTerm c x) (fun i=>evalTerm (v i) x) := by
  change evalTerm (v 2) x + 2^((evalTerm c x).size*Nat.size 1) *
    (evalTerm (v 3) x+2^((evalTerm c x).size*Nat.size 1)*evalTerm (pushT (v 1) (v 0)) x)=_
  rw [Nat.size_one,Nat.mul_one,pushT_exact]
  rfl

open ATG.BinaryPVProof

/-- Actual packed single-step code, with only two numeric inputs. -/
def packedStep {n:Nat}(tm:TM n):Code 2 :=
  .compose (packT (.var 0) (fun i=>substTerm (splitT (.var 0) (.var 1)) (stepTerm tm i)))

theorem packedStep_exact {n:Nat}(tm:TM n)(c:Nat)(a:Config n)
    (hl:stack a.tape.left<2^c.size)(hr:stack a.tape.right<2^c.size):
    evalCode (packedStep tm) ![c,pack c (enc a)]=pack c (enc (step tm a)) := by
  change evalTerm (packT (.var 0) _) ![c,pack c (enc a)]=_
  rw [packT_exact]
  change pack c _=_
  congr 1
  funext j
  rw [eval_subst]
  have hs:evalSub (splitT (.var 0) (.var 1)) ![c,pack c (enc a)]=enc a := by
    rw [show evalSub (splitT (.var 0) (.var 1)) ![c,pack c (enc a)]=
      unpack c (pack c (enc a)) from splitT_exact (.var 0) (.var 1) _]
    exact unpack_pack c (enc a) hl hr (sym_lt a.tape.head)
  rw [hs]
  exact congrFun (stepTerm_exact tm a) j

#print axioms unpack_pack
#print axioms packedStep_exact
end ATG.C2438
