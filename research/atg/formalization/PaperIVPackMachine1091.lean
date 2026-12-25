import PaperIVPackSweep1091
namespace ATG.PaperIVPack1091
open PNP.TM ATG.PaperIVPhysical1090

def qStart : Fin 21 := 0
def qX : Fin 21 := 1
def qMid (a : Bool) : Fin 21 := ⟨2+a.toNat,by cases a <;> decide⟩
def qY (a : Bool) : Fin 21 := ⟨4+a.toNat,by cases a <;> decide⟩
def qEnd (a b : Bool) : Fin 21 := ⟨6+2*a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩
def qAppend (a b : Bool) : Fin 21 := ⟨10+2*a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩
def qWriteB (b : Bool) : Fin 21 := ⟨14+b.toNat,by cases b <;> decide⟩
def qWriteZ : Fin 21 := 16
def qCheck : Fin 21 := 17
def qBackOut : Fin 21 := 18
def qBackY : Fin 21 := 19
def qBackX : Fin 21 := 20

def go (q : Fin 21) (s : Symbol) (d : Direction) : Transition 21 := ⟨.running q,s,d⟩
def bad (s : Symbol) : Transition 21 := ⟨.halted .reject,s,.stay⟩
def scanMark (q after : Fin 21) (dir : Direction) (s : Symbol) : Transition 21 :=
  match s with
  | .mark=>go after s dir
  | _=>go q s dir

def readX (s : Symbol) : Transition 21 :=
  match s with
  | .zero=>go (qMid false) .blank .right
  | .one=>go (qMid true) .blank .right
  | .blank=>go qX .blank .right
  | .mark=>go qCheck .mark .right

def readY (a : Bool) (s : Symbol) : Transition 21 :=
  match s with
  | .zero=>go (qEnd a false) .blank .right
  | .one=>go (qEnd a true) .blank .right
  | .blank=>go (qY a) .blank .right
  | .mark=>bad s

def appendA (a b : Bool) (s : Symbol) : Transition 21 :=
  match s with
  | .zero | .one=>go (qAppend a b) s .right
  | .blank=>go (qWriteB b) (bitToSymbol a) .right
  | .mark=>bad s

def writeB (b : Bool) (s : Symbol) : Transition 21 :=
  if s=.blank then go qWriteZ (bitToSymbol b) .right else bad s

def returnX (s : Symbol) : Transition 21 :=
  if s=.mark then go qStart .mark .stay else go qBackX s .left

def packTransition (q : Fin 21) (s : Symbol) : Transition 21 :=
  match q.val with
  | 0=>if s=.mark then go qX .mark .right else bad s
  | 1=>readX s
  | 2=>scanMark (qMid false) (qY false) .right s
  | 3=>scanMark (qMid true) (qY true) .right s
  | 4=>readY false s
  | 5=>readY true s
  | 6=>scanMark (qEnd false false) (qAppend false false) .right s
  | 7=>scanMark (qEnd false true) (qAppend false true) .right s
  | 8=>scanMark (qEnd true false) (qAppend true false) .right s
  | 9=>scanMark (qEnd true true) (qAppend true true) .right s
  | 10=>appendA false false s
  | 11=>appendA false true s
  | 12=>appendA true false s
  | 13=>appendA true true s
  | 14=>writeB false s
  | 15=>writeB true s
  | 16=>if s=.blank then go qBackOut .zero .left else bad s
  | 17=>match s with
       | .blank=>go qCheck s .right
       | .mark=>⟨.halted .accept,.mark,.right⟩
       | _=>bad s
  | 18=>scanMark qBackOut qBackY .left s
  | 19=>scanMark qBackY qBackX .left s
  | 20=>returnX s
  | _=>bad s

def packMachine : TM 21 := ⟨packTransition,qStart⟩

theorem tr_start : packMachine.transition qStart .mark=go qX .mark .right := rfl
theorem tr_X_blank : packMachine.transition qX .blank=go qX .blank .right := rfl
theorem tr_X_bit (a : Bool) : packMachine.transition qX (bitToSymbol a)=go (qMid a) .blank .right := by cases a <;> rfl
theorem tr_X_end : packMachine.transition qX .mark=go qCheck .mark .right := rfl
theorem tr_mid (a : Bool) (s : Symbol) : packMachine.transition (qMid a) s=scanMark (qMid a) (qY a) .right s := by cases a <;> rfl
theorem tr_Y_blank (a : Bool) : packMachine.transition (qY a) .blank=go (qY a) .blank .right := by cases a <;> rfl
theorem tr_Y_bit (a b : Bool) : packMachine.transition (qY a) (bitToSymbol b)=go (qEnd a b) .blank .right := by cases a <;> cases b <;> rfl
theorem tr_end (a b : Bool) (s : Symbol) : packMachine.transition (qEnd a b) s=scanMark (qEnd a b) (qAppend a b) .right s := by cases a <;> cases b <;> rfl
theorem tr_append (a b : Bool) (s : Symbol) : packMachine.transition (qAppend a b) s=appendA a b s := by cases a <;> cases b <;> rfl
theorem tr_writeB (b : Bool) : packMachine.transition (qWriteB b) .blank=go qWriteZ (bitToSymbol b) .right := by cases b <;> rfl
theorem tr_writeZ : packMachine.transition qWriteZ .blank=go qBackOut .zero .left := rfl
theorem tr_backOut (s : Symbol) : packMachine.transition qBackOut s=scanMark qBackOut qBackY .left s := rfl
theorem tr_backY (s : Symbol) : packMachine.transition qBackY s=scanMark qBackY qBackX .left s := rfl
theorem tr_backX (s : Symbol) : packMachine.transition qBackX s=returnX s := rfl
theorem tr_check_blank : packMachine.transition qCheck .blank=go qCheck .blank .right := rfl

theorem scanMark_other (q p : Fin 21) (dir : Direction) (s : Symbol) (h:s≠.mark) :
    scanMark q p dir s=go q s dir := by cases s <;> simp [scanMark] at h ⊢
theorem scanMark_mark (q p : Fin 21) (dir : Direction) :
    scanMark q p dir .mark=go p .mark dir := rfl
theorem returnX_other (s : Symbol) (h:s≠.mark) : returnX s=go qBackX s .left := by simp [returnX,h]

theorem bit_ne_mark (b : Bool) : bitToSymbol b≠.mark := by cases b <;> decide
theorem bit_ne_blank (b : Bool) : bitToSymbol b≠.blank := by cases b <;> decide

theorem append_bit (a b v : Bool) :
    packMachine.transition (qAppend a b) (bitToSymbol v)=go (qAppend a b) (bitToSymbol v) .right := by cases a <;> cases b <;> cases v <;> rfl
theorem append_blank (a b : Bool) :
    packMachine.transition (qAppend a b) .blank=go (qWriteB b) (bitToSymbol a) .right := by cases a <;> cases b <;> rfl

theorem write_blank_right (q p : Fin 21) (L : List Symbol) (t : Symbol)
    (h:packMachine.transition q .blank=go p t .right) :
    step packMachine (atRight q L [])=atRight p (t::L) [] := by
  simp [atRight,tapeAt,step,Tape.read,h,go,applyMove,Tape.write,Tape.moveRight]

theorem write_blank_left (q p : Fin 21) (L : List Symbol) (t : Symbol)
    (h:packMachine.transition q .blank=go p t .left) :
    step packMachine (atRight q L [])=atLeft p L [t] := by
  cases L <;> simp [atRight,tapeAt,atLeft,backTape,step,Tape.read,h,go,applyMove,Tape.write,Tape.moveLeft]

#print axioms tr_start
#print axioms tr_X_blank
#print axioms tr_X_bit
#print axioms tr_X_end
#print axioms tr_mid
#print axioms tr_Y_blank
#print axioms tr_Y_bit
#print axioms tr_end
#print axioms tr_append
#print axioms tr_writeB
#print axioms tr_writeZ
#print axioms tr_backOut
#print axioms tr_backY
#print axioms tr_backX
#print axioms tr_check_blank
#print axioms scanMark_other
#print axioms scanMark_mark
#print axioms returnX_other
#print axioms bit_ne_mark
#print axioms bit_ne_blank
#print axioms append_bit
#print axioms append_blank
#print axioms write_blank_right
#print axioms write_blank_left
end ATG.PaperIVPack1091
