import LinearReverse2926
namespace A2966
open PaperI.Native A2926 ATG.PaperII.Loader PNP.TM
open ATG.PaperII (Word)

/-- Each literal row is typed physical fields: running/terminal state,
reverse left tape, head symbol, right tape. No missing visited cells. -/
structure Wire where
  state : Word
  left : Word
  head : Word
  right : Word
  deriving DecidableEq,Repr

def symbols (xs:List Symbol):Word := blocks (fun s=>beBits 2 (symId s)) xs

def wire {n:Nat} (c:PNP.TM.Config n):Wire :=
  ⟨beBits (width n) (destId c.state),symbols c.tape.left,
   beBits 2 (symId c.tape.head),symbols c.tape.right⟩

/-- Compare every supplied row against the actual deterministic next
configuration; final is first terminal with claimed sign. -/
def checkLoop {n:Nat} (M:TM n) (yes:Bool) (c:PNP.TM.Config n) : List Wire→Bool
| []=>false
| [r]=>decide (r=wire c) && (if yes then c.state.isAccept else c.state.isReject)
| r::s::rest=>decide (r=wire c) && !c.state.isHalted &&
    checkLoop M yes (PNP.TM.step M c) (s::rest)

def traceRows {n:Nat} (M:TM n) (c:PNP.TM.Config n) : Nat→List Wire
| 0=>[wire c]
| t+1=>wire c::traceRows M (PNP.TM.step M c) t

theorem traceRows_length {n:Nat} (M:TM n) (c:PNP.TM.Config n) (t:Nat):
    (traceRows M c t).length=t+1 := by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>simp [traceRows,ih]

theorem traceRows_nonempty {n:Nat} (M:TM n) (c:PNP.TM.Config n) (t:Nat):
    traceRows M c t≠[] := by
  cases t <;> simp [traceRows]

theorem iter_step {n:Nat} (M:TM n) (c:PNP.TM.Config n) (t:Nat):
    steps M (PNP.TM.step M c) t=steps M c (t+1) := by
  rw [show t+1=1+t by omega,steps_add]
  rfl

def firstSigned {n:Nat} (M:TM n) (c:PNP.TM.Config n) (yes:Bool) (t:Nat) : Prop :=
  (∀ i<t,(steps M c i).state.isHalted=false) ∧
   (if yes then (steps M c t).state.isAccept else (steps M c t).state.isReject)=true

theorem firstSigned_succ {n:Nat} (M:TM n) (c:PNP.TM.Config n) (yes:Bool) (t:Nat):
    firstSigned M c yes (t+1) ↔ c.state.isHalted=false ∧ firstSigned M (PNP.TM.step M c) yes t := by
  constructor
  · rintro ⟨h,ht⟩
    refine ⟨h 0 (by omega),⟨?_,?_⟩⟩
    · intro i hi; rw [iter_step];exact h (i+1) (by omega)
    · simpa [iter_step] using ht
  · rintro ⟨h,hh,ht⟩
    refine ⟨?_,?_⟩
    · intro i hi
      cases i with
      | zero=>exact h
      | succ i=>rw [←iter_step];exact hh i (by omega)
    · simpa [iter_step] using ht

theorem checkLoop_exact {n:Nat} (M:TM n) (c:PNP.TM.Config n) (yes:Bool)
    (t:Nat) (rs:List Wire) (hlen:rs.length=t+1) :
    checkLoop M yes c rs=true ↔ rs=traceRows M c t ∧ firstSigned M c yes t := by
  induction t generalizing c rs with
  | zero=>
    cases rs with
    | nil=>simp at hlen
    | cons r rest=>
      have h:rest=[]:=by apply List.length_eq_zero_iff.mp; simpa using hlen
      subst rest
      simp [checkLoop,traceRows,firstSigned]
  | succ t ih=>
    cases rs with
    | nil=>simp at hlen
    | cons r rest=>
      cases rest with
      | nil=>simp at hlen
      | cons s rest=>
        have hlen':(s::rest).length=t+1:=by simp at hlen ⊢;omega
        have hh:=ih (PNP.TM.step M c) (s::rest) hlen'
        simp only [checkLoop,Bool.and_eq_true,decide_eq_true_eq,traceRows,List.cons.injEq,firstSigned_succ]
        rw [hh]
        cases c.state.isHalted <;> simp at * <;> tauto

def checkHistory {n:Nat} (M:TM n) (F:Word) (t:Nat) (yes:Bool) (rs:List Wire):Bool :=
  decide (rs.length=t+1) && checkLoop M yes (initConfig M F) rs

theorem checkHistory_exact {n:Nat} (M:TM n) (F:Word) (t:Nat) (yes:Bool) (rs:List Wire):
    checkHistory M F t yes rs=true ↔
    rs=traceRows M (initConfig M F) t ∧ firstSigned M (initConfig M F) yes t := by
  unfold checkHistory
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hl,h⟩; exact (checkLoop_exact M _ yes t rs hl).mp h
  · rintro ⟨rfl,h⟩
    have hl:=traceRows_length M (initConfig M F) t
    exact ⟨hl,(checkLoop_exact M _ yes t _ hl).mpr ⟨rfl,h⟩⟩

/-- Actual total physical tape payload grows by at most one cell a step. -/
def tapeSize (t:Tape):Nat := t.left.length+t.right.length+1

theorem tapeMove_bound (t:Tape) (d:Direction) : tapeSize (applyMove t d)≤tapeSize t+1 := by
  cases d
  · cases t with
    | mk l h r=>cases l <;> simp [applyMove,tapeSize,Tape.moveLeft] <;> omega
  · cases t with
    | mk l h r=>cases r <;> simp [applyMove,tapeSize,Tape.moveRight] <;> omega
  · simp [applyMove,tapeSize]

theorem stepSize_bound {n:Nat} (M:TM n) (c:PNP.TM.Config n):
    tapeSize (PNP.TM.step M c).tape≤tapeSize c.tape+1 := by
  cases h:c.state with
  | halted v=>simp [PNP.TM.step,h]
  | running q=>
    simp only [PNP.TM.step,h]
    exact tapeMove_bound (c.tape.write _) _

theorem iterationSize_bound {n:Nat} (M:TM n) (F:Word) (i:Nat):
    tapeSize (steps M (initConfig M F) i).tape≤F.length+i+1 := by
  induction i with
  | zero=>cases F <;> simp [initConfig,initTape,tapeSize]
  | succ i ih=>
    rw [steps_succ]
    have h:=stepSize_bound M (steps M (initConfig M F) i)
    omega

#print axioms checkLoop_exact
#print axioms checkHistory_exact
#print axioms tapeMove_bound
#print axioms stepSize_bound
#print axioms iterationSize_bound
end A2966
