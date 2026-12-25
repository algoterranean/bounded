import PaperIISourcePackedResetDone
/-! Final real input rewind and removal of the two physical origin
markers after the selected-tape cleanup. The retained appended output
is unchanged; both work tapes and all heads return to true origin. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedRewindInput
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.SourceSearchTwin
open ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedWhole
open ATG.PaperII.KeyMove (tab tab_set tab_get blank_tab)
abbrev Bits := PaperI.Native.Bits

def action (_ a w v:Nat) : Action :=
  if a=0 then ⟨1,1,0,1,0,1,0⟩ else ⟨0,0,w,1,v,1,0⟩

def rewindSpec : Spec where
  q:=1
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · decide
    · exact ⟨by change 0≤2;decide,by change 0<3;decide,hw,by change 1<3;decide,hv,by change 1<3;decide,by change 0<3;decide⟩

def blank (T:Nat) := List.replicate (T+1) 0
def originTape (T:Nat) := packed T 0 (fun _=>0)
theorem origin_read (T:Nat) : (originTape T).getD 0 0=2 := by
  exact packed_header T 0 0 (fun _=>0) (by omega)

theorem origin_clear (T:Nat) : (originTape T).set 0 0=blank T := by
  rw [originTape,←blank_origin]
  unfold blank
  rw [List.set_set]
  simp

def stepR (x:Bits) (c:Config) := step .search (some (code rewindSpec)) x c

theorem rewind_step (x:Bits) (T i:Nat) (o:Bits) (hi:0 < i) (hI:i≤x.length+1) :
    stepR x (cfg 0 i 0 0 (originTape T) (originTape T) o)=
      cfg 0 (i-1) 0 0 (originTape T) (originTape T) o := by
  unfold stepR
  rw [step_live rewindSpec x 0 i 0 0 _ _ o (by decide)
    (by rw [origin_read];decide) (by rw [origin_read];decide)]
  have hl:inputSymbol x i≠0:=by
    unfold inputSymbol
    rw [if_neg (by omega)]
    split
    · omega
    · decide
  simp [rewindSpec,action,hl,moveInput,moveHead,Nat.min_eq_right (by omega:i-1≤x.length+1),appendAction]
  -- simplify the physically preserved origin marker
  have hh:=preserve T 0 0 (fun _=>0) (by omega)
  simp [originTape,List.getD_eq_getElem?_getD] at hh ⊢
  rw [hh]

theorem rewind_run (x:Bits) (T i:Nat) (o:Bits) (hi:i≤x.length+1) :
    iterate (stepR x) (cfg 0 i 0 0 (originTape T) (originTape T) o) i=
      cfg 0 0 0 0 (originTape T) (originTape T) o := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    calc
      _=iterate (stepR x) (cfg 0 (i+1) 0 0 (originTape T) (originTape T) o) (1+i):=by congr 1 <;> omega
      _=_ := by
        rw [iter_add]
        change iterate (stepR x) (stepR x (cfg 0 (i+1) 0 0 (originTape T) (originTape T) o)) i=_
        rw [rewind_step x T _ o (by omega) hi,Nat.add_sub_cancel]
        exact ih (by omega)

theorem finish (x:Bits) (T:Nat) (o:Bits) :
    stepR x (cfg 0 0 0 0 (originTape T) (originTape T) o)=cfg 1 0 0 0 (blank T) (blank T) o := by
  unfold stepR
  rw [step_live rewindSpec x 0 0 0 0 _ _ o (by decide)
    (by rw [origin_read];decide) (by rw [origin_read];decide)]
  simp only [rewindSpec,action,inputSymbol,if_true,moveInput,moveHead,appendAction,List.append_nil,Nat.zero_add]
  change cfg 1 0 0 0 ((originTape T).set 0 0) ((originTape T).set 0 0) o=_
  rw [origin_clear]

theorem rewind_complete (x:Bits) (T i:Nat) (o:Bits) (hi:i≤x.length+1) :
    iterate (stepR x) (cfg 0 i 0 0 (originTape T) (originTape T) o) (i+1)=
      cfg 1 0 0 0 (blank T) (blank T) o := by
  rw [iterate,rewind_run x T i o hi,finish]

/-- Output-prefix property of the ORIGINAL native search semantics,
independent of machine state or stopping time. -/
def addPrefix (o:Bits) (c:Config) : Config := {c with output:=o++c.output}
theorem prefix_step (C:Code) (x:Bits) (o:Bits) (c:Config) :
    step .search (some C) x (addPrefix o c)=addPrefix o (step .search (some C) x c) := by
  have he:actualRule .search C x (addPrefix o c)=actualRule .search C x c:=rfl
  unfold step
  change (if c.state<C.q then applyRow .search x (addPrefix o c) (actualRule .search C x (addPrefix o c)) else addPrefix o c)=_
  rw [he]
  split
  · rename_i h
    simp only [h,if_true]
    simp [addPrefix,applyRow,List.append_assoc]
  · rename_i h
    simp only [h,if_false]

theorem prefix_run (C:Code) (x:Bits) (o:Bits) (c:Config) (n:Nat) :
    iterate (step .search (some C) x) (addPrefix o c) n=
      addPrefix o (iterate (step .search (some C) x) c n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterate,ih,prefix_step,iterate]

#print axioms origin_read
#print axioms origin_clear
#print axioms rewind_step
#print axioms rewind_run
#print axioms finish
#print axioms rewind_complete
#print axioms prefix_step
#print axioms prefix_run
end ATG.PaperII.SourcePackedRewindInput
