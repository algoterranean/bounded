import PhysicalTapeRepair
namespace ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchPhysical2451 PNP.TM
open ATG.PaperII.BatchRuntime2443
open ATG.PaperII.BatchModel (Raw Row)
open ATG.PaperII.PCMEnum (Routine)
noncomputable section

/-- Actual one-state ordinary stage-exit eraser. Erased cells stay allocated;
only the infinite tape content is equivalent to the answer tape. -/
def eraseToAnswer (b:Bool):TM 1 where
  start:=0
  transition:=fun _ s=>
    if s=.blank then ⟨.halted .reject,bitToSymbol b,.stay⟩
    else ⟨.running 0,.blank,.right⟩

def scanTape (L R:List Symbol):Tape:=
  match R with
  | []=>⟨L,.blank,[]⟩
  | s::rs=>⟨L,s,rs⟩

theorem scan_step (b:Bool)(L R:List Symbol)(s:Symbol)(hs:s≠.blank):
    step (eraseToAnswer b) ⟨.running 0,scanTape L (s::R)⟩=
      ⟨.running 0,scanTape (.blank::L) R⟩:=by
  cases R <;> simp [eraseToAnswer,scanTape,step,Tape.read,Tape.write,applyMove,Tape.moveRight,hs]

theorem scan_run (b:Bool)(L R:List Symbol)(h:∀ s∈R,s≠.blank):
    steps (eraseToAnswer b) ⟨.running 0,scanTape L R⟩ R.length=
      ⟨.running 0,scanTape (List.replicate R.length .blank++L) []⟩:=by
  induction R generalizing L with
  | nil=>rfl
  | cons s R ih=>
    rw [List.length_cons,Nat.add_comm,steps_add]
    change steps (eraseToAnswer b) (step (eraseToAnswer b) ⟨.running 0,scanTape L (s::R)⟩) R.length=_
    rw [scan_step b L R s (h s (by simp)),ih (.blank::L) (fun z hz=>h z (by simp [hz]))]
    rw [Nat.add_comm 1, List.replicate_succ', List.append_assoc]
    rfl

theorem blank_equiv (k:Nat):Tape.ListEquiv (List.replicate k .blank) []:=by
  intro i
  induction k generalizing i <;> cases i <;> simp_all [Tape.getAt,List.replicate_succ]

theorem erase_answer_run (b:Bool)(R:List Symbol)(h:∀ s∈R,s≠.blank):
    let c:=steps (eraseToAnswer b) ⟨.running 0,scanTape [] R⟩ (R.length+1)
    c.state=.halted .reject ∧ Tape.TapeEquiv c.tape (answerTape b):=by
  dsimp
  rw [scan_run b [] R h]
  simp only [List.append_nil]
  change (step (eraseToAnswer b) ⟨.running 0,scanTape (List.replicate R.length .blank) []⟩).state=_ ∧ _
  exact ⟨rfl,⟨rfl,blank_equiv _,Tape.ListEquiv.refl []⟩⟩

theorem erase_init_run (b:Bool)(x:List Bool):
    let c:=steps (eraseToAnswer b) ⟨.running 0,initTape x⟩ (x.length+1)
    c.state=.halted .reject ∧ Tape.TapeEquiv c.tape (answerTape b):=by
  have he:scanTape [] (x.map bitToSymbol)=initTape x:=by cases x <;> rfl
  have hr:=erase_answer_run b (x.map bitToSymbol) (by
    intro s hs; obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hs; cases v <;> decide)
  simpa [he] using hr

theorem erase_workspace_run (b:Bool)(x:List Bool):
    let c:=steps (eraseToAnswer b) ⟨.running 0,⟨[],.mark,x.map bitToSymbol⟩⟩ (x.length+2)
    c.state=.halted .reject ∧ Tape.TapeEquiv c.tape (answerTape b):=by
  have hr:=erase_answer_run b (.mark::x.map bitToSymbol) (by
    intro s hs
    rcases List.mem_cons.mp hs with h|h
    · subst s; decide
    · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h; cases v <;> decide)
  simpa [scanTape,Nat.add_assoc] using hr

#print axioms scan_run
#print axioms erase_answer_run
#print axioms erase_init_run
#print axioms erase_workspace_run
end
end ATG.PaperII.BatchPhysical2459
