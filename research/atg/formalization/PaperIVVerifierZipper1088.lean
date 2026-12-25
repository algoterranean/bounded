import PNP.TM.Execution
import PNP.TM.TapeEquivStep
import PaperIVBalancedTypedTable1087

/-! Fixed-width exact zipper tableau row for the actual repository
two-way PNP.TM machine. Optional cells distinguish an explicit blank
from a cell beyond the represented list. The local step therefore
preserves the *actual* configuration including explicit list lengths,
rather than only the infinite-tape equivalence class. -/
namespace ATG.PaperIVVerifier1088
open PNP.TM PNP.TM.Tape PNP.Strings

structure Row (n B:Nat) where
  state : MachineState n
  head : Symbol
  left : Fin (B+1)→Option Symbol
  right : Fin (B+1)→Option Symbol

def pack {n:Nat} (B:Nat) (c:Config n) : Row n B :=
  ⟨c.state,c.tape.head,fun i=>c.tape.left[i.val]?,fun i=>c.tape.right[i.val]?⟩

def front {B:Nat} (p:Fin (B+1)→Option Symbol) : Symbol := (p 0).getD Symbol.blank

def pop {B:Nat} (p:Fin (B+1)→Option Symbol) : Fin (B+1)→Option Symbol :=
  fun i=>if h:i.val+1<B+1 then p ⟨i.val+1,h⟩ else none

def push {B:Nat} (a:Symbol) (p:Fin (B+1)→Option Symbol) : Fin (B+1)→Option Symbol :=
  fun i=>if i.val=0 then some a else p ⟨i.val-1,by omega⟩

def advance {n B:Nat} (tm:TM n) (R:Row n B) : Row n B :=
  match R.state with
  | .halted _=>R
  | .running q=>
    let tr:=tm.transition q R.head
    match tr.move with
    | .stay=>⟨tr.nextState,tr.write,R.left,R.right⟩
    | .left=>⟨tr.nextState,front R.left,pop R.left,push tr.write R.right⟩
    | .right=>⟨tr.nextState,front R.right,push tr.write R.left,pop R.right⟩

theorem front_pack (B:Nat) (xs:List Symbol) :
    front (B:=B) (fun i=>xs[i.val]?)=getAt xs 0 := by
  cases xs <;> rfl

theorem pop_pack (B:Nat) (xs:List Symbol) (h:xs.length≤B+1) :
    pop (B:=B) (fun i=>xs[i.val]?)=fun i=>xs.tail[i.val]? := by
  funext i
  unfold pop
  have hh:xs.tail[i.val]?=xs[i.val+1]? := by
    cases xs <;> rfl
  rw [hh]
  split
  · rfl
  · symm;apply List.getElem?_eq_none
    omega

theorem push_pack (B:Nat) (x:Symbol) (xs:List Symbol) :
    push (B:=B) x (fun i=>xs[i.val]?)=fun i=>(x::xs)[i.val]? := by
  funext i
  unfold push
  by_cases h:i.val=0
  · simp [h]
  · rw [if_neg h]
    have he:i.val=(i.val-1)+1:=by omega
    conv_rhs=>rw [he]
    rfl

theorem advance_pack {n:Nat} (tm:TM n) (B:Nat) (c:Config n)
    (hl:c.tape.left.length≤B+1) (hr:c.tape.right.length≤B+1) :
    advance tm (pack B c)=pack B (step tm c) := by
  cases c with
  | mk st t =>
    cases st with
    | halted h=>rfl
    | running q=>
      let tr:=tm.transition q t.head
      change (match tr.move with
        | .stay=> Row.mk tr.nextState tr.write (fun i=>t.left[i.val]?) (fun i=>t.right[i.val]?)
        | .left=>Row.mk tr.nextState (front (fun i=>t.left[i.val]?)) (pop (fun i=>t.left[i.val]?)) (push tr.write (fun i=>t.right[i.val]?))
        | .right=>Row.mk tr.nextState (front (fun i=>t.right[i.val]?)) (push tr.write (fun i=>t.left[i.val]?)) (pop (fun i=>t.right[i.val]?))) =
        pack B ⟨tr.nextState,applyMove (t.write tr.write) tr.move⟩
      cases he:tr.move with
      | stay=>rfl
      | left=>
        simp only [applyMove,moveLeft_eq,Tape.write,pack]
        rw [front_pack,pop_pack B t.left hl,push_pack]
      | right=>
        simp only [applyMove,moveRight_eq,Tape.write,pack]
        rw [front_pack,push_pack,pop_pack B t.right hr]

theorem step_side_bounds {n:Nat} (tm:TM n) (c:Config n) (K:Nat)
    (hl:c.tape.left.length≤K) (hr:c.tape.right.length≤K) :
    (step tm c).tape.left.length≤K+1 ∧ (step tm c).tape.right.length≤K+1 := by
  cases c with
  | mk st t =>
    cases st with
    | halted h=>exact ⟨by simpa [step] using Nat.le_succ_of_le hl,by simpa [step] using Nat.le_succ_of_le hr⟩
    | running q=>
      change t.left.length≤K at hl
      change t.right.length≤K at hr
      let tr:=tm.transition q t.head
      change (applyMove (t.write tr.write) tr.move).left.length≤K+1 ∧
        (applyMove (t.write tr.write) tr.move).right.length≤K+1
      cases tr.move <;> simp [applyMove,moveLeft_eq,moveRight_eq,Tape.write] <;> omega

theorem init_side_bounds {n:Nat} (tm:TM n) (input:BitString) :
    (initConfig tm input).tape.left.length≤ input.length ∧ (initConfig tm input).tape.right.length≤ input.length := by
  cases input <;> simp [initConfig,initTape]

theorem steps_side_bounds {n:Nat} (tm:TM n) (input:BitString) (i:Nat) :
    (steps tm (initConfig tm input) i).tape.left.length≤ input.length+i ∧
      (steps tm (initConfig tm input) i).tape.right.length≤ input.length+i := by
  induction i with
  | zero=>simpa using init_side_bounds tm input
  | succ i ih=>exact step_side_bounds tm _ _ ih.1 ih.2

theorem pack_injective_bounded {n:Nat} (B:Nat) (a b:Config n)
    (ha:a.tape.left.length≤B+1) (ha':a.tape.right.length≤B+1)
    (hb:b.tape.left.length≤B+1) (hb':b.tape.right.length≤B+1)
    (he:pack B a=pack B b) : a=b := by
  have hs:=congrArg Row.state he
  have hh:=congrArg Row.head he
  have hL:=congrArg Row.left he
  have hR:=congrArg Row.right he
  have hleft:a.tape.left=b.tape.left := by
    apply List.ext_getElem?
    intro i
    by_cases hi:i<B+1
    · exact congrFun hL ⟨i,hi⟩
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have hright:a.tape.right=b.tape.right := by
    apply List.ext_getElem?
    intro i
    by_cases hi:i<B+1
    · exact congrFun hR ⟨i,hi⟩
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  cases a with
  | mk sa ta => cases b with
    | mk sb tb => cases ta with
      | mk la headA ra => cases tb with
        | mk lb headB rb =>
          change sa=sb at hs
          change headA=headB at hh
          change la=lb at hleft
          change ra=rb at hright
          subst_vars
          rfl

end ATG.PaperIVVerifier1088
