import FixedExecRepair
import PNP.TM.CleanTransducer

/-! Actual finite ordinary-machine entry and exit shims for the mixed
raw/marked physical solver frame. A core transducer can work entirely
on canonical bitstrings while the outer loop retains the original
literal input and marked state tape on continuation. -/
namespace ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchPhysical2451
open ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchRuntime2443
open ATG.PaperII.BatchModel (Raw Row)
open ATG.PaperII.BatchPrefixRuntime (full)
open PaperI.Native (mark)
open PNP.TM PNP.TM.Tape PNP.Strings
noncomputable section
set_option maxHeartbeats 1200000

def entry:TM 2 where
  start:=0
  transition:=fun q s=>
    if q.val=0 then
      if s=.mark then ⟨.halted .accept,.one,.stay⟩
      else ⟨.running 1,s,.left⟩
    else ⟨.halted .accept,.zero,.stay⟩

def exit:TM 2 where
  start:=0
  transition:=fun q s=>
    if q.val=0 then
      if s=.one then ⟨.halted .accept,.mark,.stay⟩
      else ⟨.running 1,.blank,.right⟩
    else ⟨.halted .reject,s,.stay⟩

theorem entry_initial (b:Bool)(w:Raw):
    steps entry ⟨.running entry.start,initTape (b::w)⟩ 2=
      ⟨.halted .accept,initTape (false::b::w)⟩:=by
  cases b <;> rfl

theorem entry_resume (w:Raw):
    steps entry ⟨.running entry.start,⟨[],.mark,w.map bitToSymbol⟩⟩ 1=
      ⟨.halted .accept,initTape (true::w)⟩:=rfl

theorem exit_continue (w:Raw):
    steps exit ⟨.running exit.start,initTape (true::w)⟩ 1=
      ⟨.halted .accept,⟨[],.mark,w.map bitToSymbol⟩⟩:=rfl

theorem exit_answer (b:Bool):
    let c:=steps exit ⟨.running exit.start,initTape [false,b]⟩ 2
    c.state=.halted .reject ∧ TapeEquiv c.tape (answerTape b):=by
  cases b <;> exact ⟨rfl,⟨rfl,ListEquiv.blank_nil,ListEquiv.refl []⟩⟩

def taggedEntry (m:Nat)(F:Raw)(ps:List Pair):Raw:=
  if ps=schedule m then false::full (List.replicate m true) F
  else true::statePayload m F ps

theorem full_nonempty (m:Nat)(F:Raw):full (List.replicate m true) F≠[]:=by
  simp [full]

theorem entry_state (m:Nat)(F:Raw)(ps:List Pair):
    ∃ t≤2,steps entry ⟨.running entry.start,stateTape m F ps⟩ t=
      ⟨.halted .accept,initTape (taggedEntry m F ps)⟩:=by
  by_cases h:ps=schedule m
  · rw [stateTape,taggedEntry,if_pos h,if_pos h]
    generalize he:full (List.replicate m true) F=w
    cases w with
    | nil=>exact False.elim ((full_nonempty m F) he)
    | cons b w=>exact ⟨2,le_rfl,entry_initial b w⟩
  · rw [stateTape,taggedEntry,if_neg h,if_neg h]
    exact ⟨1,by decide,entry_resume _⟩

theorem suffix_tail_not_full (m:Nat)(ij:Pair)(ps:List Pair)(h:Suffix m (ij::ps)):
    ps≠schedule m:=by
  obtain ⟨pre,hpre⟩:=h
  intro he
  have hh:=congrArg List.length hpre
  simp only [List.length_append,List.length_cons] at hh
  rw [←he] at hh
  omega

def taggedContinue (m:Nat)(F:Raw)(ps:List Pair):Raw:=true::statePayload m F ps
def taggedAnswer (b:Bool):Raw:=[false,b]

theorem exit_state (m:Nat)(F:Raw)(ij:Pair)(ps:List Pair)(h:Suffix m (ij::ps)):
    steps exit ⟨.running exit.start,initTape (taggedContinue m F ps)⟩ 1=
      ⟨.halted .accept,stateTape m F ps⟩ :=by
  rw [stateTape,if_neg (suffix_tail_not_full m ij ps h)]
  exact exit_continue _

#print axioms entry_state
#print axioms exit_state
#print axioms exit_answer
end
end ATG.PaperII.BatchPhysical2471
