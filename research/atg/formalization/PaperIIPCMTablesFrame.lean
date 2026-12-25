import PaperIIPCMOutputDrain

/-! The actual nested pair list encoding uses the literal unary length
header followed by the unmarked element bits, with all final true
markers appended only after the complete list. This controller emits
either the genuine unary header (including its false separator) or the
raw element payload from the packed physical output cells. It does not
read a precomputed length or word. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesFrame
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
open PCMSearchBuffer (buffer digit)
def action (header:Bool) (s _a w v:Nat) : Action :=
  if s=0 then
    if w=0 then ⟨2,1,w,1,v,1,if header then 1 else 0⟩
    else ⟨1,1,w,2,v,1,if header then 2 else w⟩
  else ⟨0,1,w,2,v,1,0⟩
def spec (header:Bool) : Spec where
  q:=2
  action:=action header
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    cases header <;> unfold action <;> split
    all_goals (try split) <;> simp [hw,hv]

theorem tick (header:Bool) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<2) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec header))) F (cfg T s h k l A B out)=
      let r:=action header s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      cfg T r.dest h (moveHead k r.workMove) l A B (out++appendAction .search r.out) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  have hi : moveInput F.length h 1=h:=by simp [moveInput,moveHead,hh]
  let r:=action header s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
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

theorem emitBit (header:Bool) (F : Word) (T b h k j : Nat) (A B : List Nat) (out : Word) (bit : Bool)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B)
    (hd:A.getD (cell b j) 0=digit bit) :
    iter (step .search (some (code (spec header))) F)
      (cfg T 0 h (cell b j) k A B out) 2=
      cfg T 0 h (cell b (j+1)) k A B (out++[if header then true else bit]) := by
  have h0:=tick header F T 0 h (cell b j) k A B out (by decide) hh gA gB
  have h1:=tick header F T 1 h (cell b j+1) k A B (out++[if header then true else bit]) (by decide) hh gA gB
  rw [hd] at h0
  cases header <;> cases bit <;> simp [action,digit,moveHead,appendAction] at h0 h1
  all_goals simp only [iter];rw [h0,h1];congr 1

theorem emitZero (header:Bool) (F : Word) (T b h k j : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) (hz:A.getD (cell b j) 0=0) :
    step .search (some (code (spec header))) F (cfg T 0 h (cell b j) k A B out)=
      cfg T (spec header).q h (cell b j) k A B (out++if header then [false] else []) := by
  have h:=tick header F T 0 h (cell b j) k A B out (by decide) hh gA gB
  rw [hz] at h
  cases header <;> simpa [spec,action,moveHead,appendAction] using h

theorem emitPrefix (header:Bool) (F : Word) (T b L h k j : Nat) (A B : List Nat) (out initialOut : Word)
    (hh:h≤F.length+1) (gB:Good B) (hj:j≤out.length) (ho:out.length≤L)
    (S:Sector A b L out.length (fun i=>(buffer L out).getD i 0)) :
    iter (step .search (some (code (spec header))) F)
      (cfg T 0 h (cell b 0) k A B initialOut) (2*j)=
      cfg T 0 h (cell b j) k A B (initialOut++(out.take j).map (fun bit=>if header then true else bit)) := by
  induction j with
  | zero=>simp [iter]
  | succ j ih =>
    have hdata:A.getD (cell b j) 0=digit (out.getD j false):=
      (S.cells j (by omega)).trans (PCMSearchBuffer.buffer_data _ _ _ (by omega))
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega),
      emitBit _ _ _ _ _ _ _ _ _ _ _ hh S.good gB hdata]
    have he:=List.take_succ_eq_append_getElem (show j<out.length by omega)
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j<out.length by omega)]
    simp only [List.map_append,List.map_cons,List.map_nil,Option.getD_some,List.append_assoc]

theorem emitAll (header:Bool) (F : Word) (T b L h k : Nat) (A B : List Nat) (out initialOut : Word)
    (hh:h≤F.length+1) (gB:Good B) (ho:out.length≤L)
    (S:Sector A b L out.length (fun i=>(buffer L out).getD i 0)) :
    iter (step .search (some (code (spec header))) F)
      (cfg T 0 h (cell b 0) k A B initialOut) (2*out.length+1)=
      cfg T (spec header).q h (cell b out.length) k A B
        ((initialOut++out.map (fun bit=>if header then true else bit))++if header then [false] else []) := by
  have hz:A.getD (cell b out.length) 0=0:=(S.cells _ ho).trans (PCMSearchBuffer.buffer_head _ _ ho)
  rw [iter,emitPrefix _ _ _ _ _ _ _ _ _ _ _ _ hh gB (by omega) ho S,List.take_length]
  exact emitZero _ _ _ _ _ _ _ _ _ _ hh S.good gB hz
#print axioms tick
#print axioms emitBit
#print axioms emitZero
#print axioms emitPrefix
#print axioms emitAll
end ATG.PaperII.PCMTablesFrame
