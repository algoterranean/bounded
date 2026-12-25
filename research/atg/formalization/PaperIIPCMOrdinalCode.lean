import PaperIIPCMRemaining1055
import PaperIIPCMVerifyLoadCode
import PaperINativeSATCarry
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMOrdinalCode
open PaperI.Native
open PCMEnum (wordCode wordAt wordAt_complete wordAt_inverse)
open PaperI.NativeSATTape
open PCMCounter
open PCMClockSplice (zeroTape)
open PCMCutoff (iter iter_add)

/-! Native ordinal generator for permit record enumeration.  The input
is used only by its length. A real little-endian binary work counter
starts at 1, advances once per physical input data cell, then emits
all counter bits except its highest 1. Thus it outputs the exact
wordAt n (not conventional binary n), followed by one true marker. -/
def inc : Word→Word
  | []=>[false]
  | false::w=>true::w
  | true::w=>false::inc w

def bump : Word→Word
  | []=>[true]
  | false::w=>true::w
  | true::w=>false::bump w

theorem inc_code (w : Word) : wordCode (inc w)=wordCode w+1 := by
  induction w with
  | nil=>rfl
  | cons b w ih=>cases b <;> simp [inc,wordCode,ih] <;> omega

theorem bump_mark (w : Word) : bump (mark w)=mark (inc w) := by
  induction w with
  | nil=>rfl
  | cons b w ih=>simp [mark] at ih;cases b <;> simp [bump,mark,inc,ih]

theorem inc_wordAt (n : Nat) : inc (wordAt n)=wordAt (n+1) := by
  have h:wordCode (inc (wordAt n))=n+1:=by rw [inc_code,wordAt_inverse]
  rw [←wordAt_complete (inc (wordAt n)),h]

theorem bump_wordAt (n : Nat) : bump (mark (wordAt n))=mark (wordAt (n+1)) := by
  rw [bump_mark,inc_wordAt]

theorem bump_length (w : Word) : w.length≤(bump w).length ∧ (bump w).length≤w.length+1 := by
  induction w with
  | nil=>decide
  | cons b w ih=>cases b <;> simp [bump] <;> omega

def q : Nat:=8

def action (s a w : Nat) : Action :=
  if s=0 then ⟨1,2,w,2,0⟩
  else if s=1 then ⟨2,1,2,0,0⟩
  else if s=2 then
    if a=3 then ⟨5,1,w,2,0⟩
    else ⟨3,1,w,2,0⟩
  else if s=3 then
    if w=2 then ⟨3,1,1,2,0⟩
    else ⟨4,1,2,0,0⟩
  else if s=4 then
    if w=0 then ⟨2,2,0,1,0⟩
    else ⟨4,1,w,0,0⟩
  else if s=5 then
    if w=0 then ⟨q,1,w,1,2⟩
    else ⟨5+w,1,w,2,0⟩
  else if w=0 then ⟨q,1,w,1,2⟩
  else ⟨5+w,1,w,2,s-5⟩

def spec : Spec where
  q:=q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    have hS:s=0∨s=1∨s=2∨s=3∨s=4∨s=5∨s=6∨s=7:=by change s<8 at hs;omega
    have hA:a=0∨a=1∨a=2∨a=3:=by omega
    have hW:w=0∨w=1∨w=2:=by omega
    rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hA with rfl|rfl|rfl|rfl <;> rcases hW with rfl|rfl|rfl <;> decide

def run (F : Word) (c : Config) (n : Nat) : Config :=
  iter (step .search (some (code spec)) F) c n

theorem run_add (F : Word) (c : Config) (m n : Nat) :
    run F c (m+n)=run F (run F c m) n := by unfold run;exact iter_add _ _ _ _

theorem rawStep (F : Word) (T s h k : Nat) (A : List Nat) (out : Word) (hs:s<8)
    (hw:A.getD k 0<3) :
    let r:=action s (inputSymbol F h) (A.getD k 0)
    step .search (some (code spec)) F (cfg T s h k A out)=
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (A.set k r.write)
        (out++appendAction .search r.out) :=
  step_live _ _ _ _ _ _ _ _ hs hw

#print axioms inc_code
#print axioms bump_wordAt
#print axioms rawStep
end ATG.PaperII.PCMOrdinalCode
