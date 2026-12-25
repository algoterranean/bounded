import PaperIVVerifierTableau1088

/-! Actual finite one-hot Boolean update network for the local zipper
tableau. A fixed transition table selector chooses the genuine machine
transition; all output bits are elementary bounded OR/AND/muxes of
previous row bits. No assumed evaluator or supplied computation trace. -/
namespace ATG.PaperIVVerifier1088
open PNP.TM PNP.TM.Tape PNP.Strings

def stateCode {n:Nat} : MachineState n→Nat
  | .running q=>q.val
  | .halted .accept=>n
  | .halted .reject=>n+1

theorem state_code_inj {n:Nat} (a b:MachineState n) (h:stateCode a=stateCode b) : a=b := by
  cases a with
  | running i=>
    cases b with
    | running j=>congr;exact Fin.ext h
    | halted h'=>cases h' <;> simp [stateCode] at h <;> omega
  | halted h'=>
    cases b with
    | running i=>cases h' <;> simp [stateCode] at h <;> omega
    | halted k=>cases h' <;> cases k <;> simp_all [stateCode]

theorem state_code_bound {n:Nat} (s:MachineState n) : stateCode s<n+2 := by
  cases s with
  | running q=>simp [stateCode];omega
  | halted h=>cases h <;> simp [stateCode]

def alphabet : List Symbol := [.zero,.one,.blank,.mark]
def optionalAlphabet : List (Option Symbol) := none::alphabet.map some

theorem symbol_mem (s:Symbol) : s∈alphabet := by cases s <;> decide
theorem optional_mem (s:Option Symbol) : s∈optionalAlphabet := by cases s with
  | none=>decide
  | some a=>cases a <;> decide

structure BoolRow (n B:Nat) where
  state:Fin (n+2)→Bool
  head:Symbol→Bool
  left:Fin (B+1)→Option Symbol→Bool
  right:Fin (B+1)→Option Symbol→Bool

def encode {n B:Nat} (R:Row n B) : BoolRow n B :=
  ⟨fun t=>decide (t.val=stateCode R.state),fun s=>decide (s=R.head),
    fun i a=>decide (a=R.left i),fun i a=>decide (a=R.right i)⟩

def runningFlag {n B:Nat} (R:BoolRow n B) (q:Fin n) : Bool :=
  R.state ⟨q.val,by omega⟩
def haltedFlag {n B:Nat} (R:BoolRow n B) : Bool :=
  R.state ⟨n,by omega⟩ || R.state ⟨n+1,by omega⟩

def dispatch {n B:Nat} (tm:TM n) (R:BoolRow n B) (keep:Bool) (act:Transition n→Bool) : Bool :=
  if haltedFlag R then keep
  else (List.finRange n).any (fun q=>alphabet.any (fun s=>
    runningFlag R q && R.head s && act (tm.transition q s)))

theorem dispatch_encoded {n B:Nat} (tm:TM n) (R:Row n B) (keep:Bool) (act:Transition n→Bool) :
    dispatch tm (encode R) keep act =
      match R.state with
      | .halted _=>keep
      | .running q=>act (tm.transition q R.head) := by
  cases R with
  | mk st hd l r =>
    cases st with
    | halted h=>cases h <;> simp [dispatch,haltedFlag,encode,stateCode]
    | running q=>
      have h0:n≠q.val:=by omega
      have h1:n+1≠q.val:=by omega
      simp only [dispatch,haltedFlag,encode,stateCode,h0,h1,decide_false,Bool.false_or,if_false]
      have hs : ((List.finRange n).any (fun q'=>alphabet.any (fun s=>
          runningFlag (encode (⟨.running q,hd,l,r⟩:Row n B)) q' &&
            (encode (⟨.running q,hd,l,r⟩:Row n B)).head s && act (tm.transition q' s))))=true ↔
          act (tm.transition q hd)=true := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨q',hq',hs⟩
          obtain ⟨s,hs,hb⟩:=List.any_eq_true.mp hs
          simp [runningFlag,encode,stateCode,Bool.and_eq_true] at hb
          obtain ⟨⟨hq,hs⟩,hb⟩:=hb
          have hq':q'=q:=Fin.ext hq
          simpa [hq',hs] using hb
        · intro hb
          exact ⟨q,List.mem_finRange q,(List.any_eq_true).mpr ⟨hd,symbol_mem hd,by simp [runningFlag,encode,stateCode,hb]⟩⟩
      exact ATG.PaperIVBalanced1081.bool_of_true_iff _ _ hs

def frontBit {B:Nat} (p:Fin (B+1)→Option Symbol→Bool) (s:Symbol) : Bool :=
  p 0 (some s) || (decide (s=Symbol.blank) && p 0 none)
def popBit {B:Nat} (p:Fin (B+1)→Option Symbol→Bool) (i:Fin (B+1)) (a:Option Symbol) : Bool :=
  if h:i.val+1<B+1 then p ⟨i.val+1,h⟩ a else decide (a=none)
def pushBit {B:Nat} (a:Symbol) (p:Fin (B+1)→Option Symbol→Bool) (i:Fin (B+1)) (v:Option Symbol) : Bool :=
  if i.val=0 then decide (v=some a) else p ⟨i.val-1,by omega⟩ v

theorem front_bit_exact {B:Nat} (p:Fin (B+1)→Option Symbol) (s:Symbol) :
    frontBit (fun i a=>decide (a=p i)) s=decide (s=front p) := by
  cases he:p 0 <;> simp [frontBit,front,he,Option.getD]

theorem pop_bit_exact {B:Nat} (p:Fin (B+1)→Option Symbol) (i:Fin (B+1)) (a:Option Symbol) :
    popBit (fun i a=>decide (a=p i)) i a=decide (a=pop p i) := by
  unfold popBit pop
  split <;> simp_all

theorem push_bit_exact {B:Nat} (s:Symbol) (p:Fin (B+1)→Option Symbol) (i:Fin (B+1)) (a:Option Symbol) :
    pushBit s (fun i a=>decide (a=p i)) i a=decide (a=push s p i) := by
  unfold pushBit push
  split <;> simp_all

def advanceBits {n B:Nat} (tm:TM n) (R:BoolRow n B) : BoolRow n B :=
  ⟨fun t=>dispatch tm R (R.state t) (fun tr=>decide (t.val=stateCode tr.nextState)),
    fun a=>dispatch tm R (R.head a) (fun tr=>match tr.move with
      | .stay=>decide (a=tr.write)
      | .left=>frontBit R.left a
      | .right=>frontBit R.right a),
    fun i a=>dispatch tm R (R.left i a) (fun tr=>match tr.move with
      | .stay=>R.left i a
      | .left=>popBit R.left i a
      | .right=>pushBit tr.write R.left i a),
    fun i a=>dispatch tm R (R.right i a) (fun tr=>match tr.move with
      | .stay=>R.right i a
      | .left=>pushBit tr.write R.right i a
      | .right=>popBit R.right i a)⟩

theorem bool_row_ext {n B:Nat} (A C:BoolRow n B)
    (hs:A.state=C.state) (hh:A.head=C.head) (hl:A.left=C.left) (hr:A.right=C.right) : A=C := by
  cases A;cases C;simp_all

theorem advance_bits_exact {n B:Nat} (tm:TM n) (R:Row n B) :
    advanceBits tm (encode R)=encode (advance tm R) := by
  apply bool_row_ext
  · funext t
    simp only [advanceBits]
    rw [dispatch_encoded]
    cases R with
    | mk st hd l r =>
      cases st with
      | halted h=>rfl
      | running q=>cases he:(tm.transition q hd).move <;> simp [advance,encode,he]
  · funext a
    simp only [advanceBits]
    rw [dispatch_encoded]
    cases R with
    | mk st hd l r =>
      cases st with
      | halted h=>rfl
      | running q=>cases he:(tm.transition q hd).move <;> simp [advance,encode,he,front_bit_exact]
  · funext i a
    simp only [advanceBits]
    rw [dispatch_encoded]
    cases R with
    | mk st hd l r =>
      cases st with
      | halted h=>rfl
      | running q=>cases he:(tm.transition q hd).move <;> simp [advance,encode,he,pop_bit_exact,push_bit_exact]
  · funext i a
    simp only [advanceBits]
    rw [dispatch_encoded]
    cases R with
    | mk st hd l r =>
      cases st with
      | halted h=>rfl
      | running q=>cases he:(tm.transition q hd).move <;> simp [advance,encode,he,pop_bit_exact,push_bit_exact]

end ATG.PaperIVVerifier1088
