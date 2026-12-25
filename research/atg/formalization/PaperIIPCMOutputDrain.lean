import PaperIIPCMSearchBuffer

/-! Actual packed-output suffix emitter. The third virtual source sector
has data trits 1/2 (source false/true) followed by a zero stop symbol.
Read paired physical flag/data cells in order, emit the stored source
bits at genuine append actions, and emit the final marker on the
first actual zero. This module assumes the caller has reached the
sector's first data cell after acceptance; it never authorizes emission
on a live or failed source history. -/
namespace ATG.PaperII.PCMOutputDrain
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
open PCMSearchBuffer (buffer digit)

def action (s _a w v : Nat) : Action :=
  if s=0 then
    if w=0 then ⟨2,1,w,1,v,1,2⟩ else ⟨1,1,w,2,v,1,w⟩
  else ⟨0,1,w,2,v,1,0⟩

def spec : PCMSearchTwin.Spec where
  q:=2
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · split <;> simp [hw,hv]
    · simp [hw,hv]

theorem tick (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<2) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code spec)) F (cfg T s h k l A B out)=
      let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      cfg T r.dest h (moveHead k r.workMove) l A B (out++appendAction .search r.out) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  have hi : moveInput F.length h 1=h:=by simp [moveInput,moveHead,hh]
  let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hR : r.write=A.getD k 0 ∧ r.write2=B.getD l 0 ∧ r.inputMove=1 ∧ r.workMove2=1 := by
    dsimp [r,action]
    split
    · split <;> simp
    · simp
  obtain ⟨hw,hv,hinput,hm⟩:=hR
  change cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out)=
    cfg T r.dest h (moveHead k r.workMove) l A B (out++appendAction .search r.out)
  rw [hw,hv,hinput,hm,hi,PCMRight.set_same,PCMRight.set_same]
  simp [moveHead]

theorem emitBit (F : Word) (T b h k j : Nat) (A B : List Nat) (out : Word) (bit : Bool)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B)
    (hd:A.getD (cell b j) 0=digit bit) :
    iter (step .search (some (code spec)) F)
      (cfg T 0 h (cell b j) k A B out) 2=
      cfg T 0 h (cell b (j+1)) k A B (out++[bit]) := by
  have h0:=tick F T 0 h (cell b j) k A B out (by decide) hh gA gB
  have h1:=tick F T 1 h (cell b j+1) k A B (out++[bit]) (by decide) hh gA gB
  rw [hd] at h0
  cases bit <;> simp [action,digit,moveHead,appendAction] at h0 h1
  all_goals simp only [iter];rw [h0,h1];congr 1

theorem emitZero (F : Word) (T b h k j : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) (hz:A.getD (cell b j) 0=0) :
    step .search (some (code spec)) F (cfg T 0 h (cell b j) k A B out)=
      cfg T spec.q h (cell b j) k A B (mark out) := by
  have h:=tick F T 0 h (cell b j) k A B out (by decide) hh gA gB
  rw [hz] at h
  simpa [spec,action,moveHead,appendAction,mark] using h

theorem emitPrefix (F : Word) (T b L h k j : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gB:Good B) (hj:j≤out.length) (ho:out.length≤L)
    (S:Sector A b L out.length (fun i=>(buffer L out).getD i 0)) :
    iter (step .search (some (code spec)) F)
      (cfg T 0 h (cell b 0) k A B []) (2*j)=
      cfg T 0 h (cell b j) k A B (out.take j) := by
  induction j with
  | zero=>rfl
  | succ j ih =>
    have hdata:A.getD (cell b j) 0=digit (out.getD j false):=
      (S.cells j (by omega)).trans (PCMSearchBuffer.buffer_data _ _ _ (by omega))
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega),
      emitBit _ _ _ _ _ _ _ _ _ _ hh S.good gB hdata]
    have he:=List.take_succ_eq_append_getElem (show j<out.length by omega)
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j<out.length by omega)]
    rfl

theorem emitAll (F : Word) (T b L h k : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gB:Good B) (ho:out.length≤L)
    (S:Sector A b L out.length (fun i=>(buffer L out).getD i 0)) :
    iter (step .search (some (code spec)) F)
      (cfg T 0 h (cell b 0) k A B []) (2*out.length+1)=
      cfg T spec.q h (cell b out.length) k A B (mark out) := by
  have hz:A.getD (cell b out.length) 0=0:=(S.cells _ ho).trans (PCMSearchBuffer.buffer_head _ _ ho)
  rw [iter,emitPrefix _ _ _ _ _ _ _ _ _ _ hh gB (by omega) ho S,List.take_length]
  exact emitZero _ _ _ _ _ _ _ _ _ hh S.good gB hz

#print axioms tick
#print axioms emitAll
end ATG.PaperII.PCMOutputDrain
