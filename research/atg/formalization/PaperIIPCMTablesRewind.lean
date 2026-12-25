import PaperIIPCMTablesFrame
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesRewind
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
def action (s _a w v:Nat) : Action :=
  if s=0 then ⟨1,1,w,0,v,1,0⟩
  else if s=1 then
    if w=2 then ⟨3,1,w,1,v,1,0⟩ else ⟨2,1,w,0,v,1,0⟩
  else ⟨1,1,w,0,v,1,0⟩
def spec : Spec where
  q:=3
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · simp [hw,hv]
    · split
      · split <;> simp [hw,hv]
      · simp [hw,hv]

theorem tick (F:Word) (T s h k l:Nat) (A B:List Nat) (out:Word)
    (hs:s<3) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code spec)) F (cfg T s h k l A B out)=
    let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
    cfg T r.dest h (moveHead k r.workMove) l A B out := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hr:r.write=A.getD k 0 ∧ r.write2=B.getD l 0 ∧ r.inputMove=1 ∧ r.workMove2=1 ∧ r.out=0:=by
    dsimp [r,action]
    split <;> (try split) <;> (try split) <;> simp
  obtain ⟨hw,hv,hi,hm,ho⟩:=hr
  change cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out)=_
  rw [hw,hv,hi,hm,ho,PCMRight.set_same,PCMRight.set_same]
  simp [moveInput,moveHead,hh,appendAction,r]

theorem backPair (F:Word) (T b L h l j g:Nat) (A B:List Nat) (D:Nat→Nat) (out:Word)
    (hh:h≤F.length+1) (gB:Good B) (S:Sector A b L g D) (hj:j≤L) :
    iter (step .search (some (code spec)) F)
      (cfg T 1 h (flag b j) l A B out) 2=
      cfg T 1 h (if j=0 then b else flag b (j-1)) l A B out := by
  have hw:A.getD (flag b j) 0≠2:=by rw [S.flags j hj];split <;> decide
  have h0:=tick F T 1 h (flag b j) l A B out (by decide) hh S.good gB
  have h1:=tick F T 2 h (flag b j-1) l A B out (by decide) hh S.good gB
  simp only [action,show ¬(1:Nat)=0 by decide,if_false,if_true,if_neg hw,moveHead,Nat.add_zero] at h0
  simp [action,moveHead] at h1
  simp only [iter]
  rw [h0,h1]
  congr 1
  unfold flag
  split <;> omega
theorem pairs (F:Word) (T b L h l j g:Nat) (A B:List Nat) (D:Nat→Nat) (out:Word)
    (hh:h≤F.length+1) (gB:Good B) (S:Sector A b L g D) (hj:j≤L) :
    iter (step .search (some (code spec)) F) (cfg T 1 h (flag b j) l A B out) (2*(j+1))=
      cfg T 1 h b l A B out := by
  induction j with
  | zero=>simpa using backPair F T b L h l 0 g A B D out hh gB S (by omega)
  | succ j ih=>
    rw [show 2*(j+1+1)=2+2*(j+1) by omega,iter_add]
    rw [backPair F T b L h l (j+1) g A B D out hh gB S (by omega)]
    simpa using ih (by omega)

theorem rewind (F:Word) (T b L h l j g:Nat) (A B:List Nat) (D:Nat→Nat) (out:Word)
    (hh:h≤F.length+1) (gB:Good B) (S:Sector A b L g D) (hj:j≤L) :
    iter (step .search (some (code spec)) F) (cfg T 0 h (cell b j) l A B out) (2*j+4)=
      cfg T spec.q h b l A B out := by
  have h0:=tick F T 0 h (cell b j) l A B out (by decide) hh S.good gB
  have hstart:step .search (some (code spec)) F (cfg T 0 h (cell b j) l A B out)=
      cfg T 1 h (flag b j) l A B out:=by simpa [action,moveHead,cell,flag] using h0
  have h1:=tick F T 1 h b l A B out (by decide) hh S.good gB
  rw [S.left] at h1
  have hfinish:step .search (some (code spec)) F (cfg T 1 h b l A B out)=
      cfg T spec.q h b l A B out:=by simpa [action,spec,moveHead] using h1
  rw [show 2*j+4=(1+2*(j+1))+1 by omega,iter,iter_add,iter,iter,hstart,
    pairs F T b L h l j g A B D out hh gB S hj,hfinish]
#print axioms tick
#print axioms backPair
#print axioms pairs
#print axioms rewind
end ATG.PaperII.PCMTablesRewind
