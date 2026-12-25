import PaperIIPCMOutputDrain

/-! One physical encoded-sector skip on the actual search machine,
without any append. Inspect only the actual flag cells, skipping
all intervening data (which may themselves be trit 2). The phase
terminal is at the next actual sector boundary. -/
namespace ATG.PaperII.PCMOutputSkip
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)

def action (s _a w v : Nat) : Action :=
  if s=0 then ⟨1,1,w,2,v,1,0⟩
  else if s=1 then ⟨2,1,w,2,v,1,0⟩
  else if s=2 then
    if w=2 then ⟨4,1,w,1,v,1,0⟩ else ⟨3,1,w,2,v,1,0⟩
  else ⟨2,1,w,2,v,1,0⟩

def spec : PCMSearchTwin.Spec where
  q:=4
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · simp [hw,hv]
    · split
      · simp [hw,hv]
      · split
        · split <;> simp [hw,hv]
        · simp [hw,hv]

theorem tick (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<4) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code spec)) F (cfg T s h k l A B out)=
      let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      cfg T r.dest h (moveHead k r.workMove) l A B out := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  have hi:moveInput F.length h 1=h:=by simp [moveInput,moveHead,hh]
  let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hR:r.write=A.getD k 0 ∧ r.write2=B.getD l 0 ∧ r.inputMove=1 ∧ r.workMove2=1 ∧ r.out=0:=by
    dsimp [r,action]
    split
    · simp
    · split
      · simp
      · split
        · split <;> simp
        · simp
  obtain ⟨hw,hv,hinput,hm,ho⟩:=hR
  change cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out)=
      cfg T r.dest h (moveHead k r.workMove) l A B out
  rw [hw,hv,hinput,hm,ho,hi,PCMRight.set_same,PCMRight.set_same]
  simp [moveHead,appendAction]

theorem start (F : Word) (T b h k : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    iter (step .search (some (code spec)) F) (cfg T 0 h b k A B out) 2=
      cfg T 2 h (flag b 0) k A B out := by
  have h1:=tick F T 0 h b k A B out (by decide) hh gA gB
  have h2:=tick F T 1 h (b+1) k A B out (by decide) hh gA gB
  simp [action,moveHead] at h1 h2
  simp only [iter]
  rw [h1,h2]
  rfl

theorem pairStep (F : Word) (T b h k j : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) (hf:A.getD (flag b j) 0≠2) :
    iter (step .search (some (code spec)) F) (cfg T 2 h (flag b j) k A B out) 2=
      cfg T 2 h (flag b (j+1)) k A B out := by
  have h1:=tick F T 2 h (flag b j) k A B out (by decide) hh gA gB
  have h2:=tick F T 3 h (flag b j+1) k A B out (by decide) hh gA gB
  simp only [action,show ¬(2:Nat)=0 by decide,if_false,show ¬(2:Nat)=1 by decide,if_true,hf] at h1
  simp [moveHead] at h1
  simp [action,moveHead] at h2
  simp only [iter];rw [h1,h2]
  congr 1

theorem skipPairs (F : Word) (T b L h k j p : Nat) (A B : List Nat) (out : Word) (D : Nat→Nat)
    (hh:h≤F.length+1) (gB:Good B) (hj:j≤L+1) (S:Sector A b L p D) :
    iter (step .search (some (code spec)) F) (cfg T 2 h (flag b 0) k A B out) (2*j)=
      cfg T 2 h (flag b j) k A B out := by
  induction j with
  | zero=>rfl
  | succ j ih =>
    have hf:A.getD (flag b j) 0≠2:=by rw [S.flags j (by omega)];split <;> decide
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega),pairStep _ _ _ _ _ _ _ _ _ hh S.good gB hf]

theorem skipAll (F : Word) (T b L h k p : Nat) (A B : List Nat) (out : Word) (D : Nat→Nat)
    (hh:h≤F.length+1) (gB:Good B) (S:Sector A b L p D) :
    iter (step .search (some (code spec)) F) (cfg T 0 h b k A B out) (2*L+5)=
      cfg T spec.q h (stop b L) k A B out := by
  let f:=step .search (some (code spec)) F
  let c:=cfg T 0 h b k A B out
  have h0:=start F T b h k A B out hh S.good gB
  have h1:=skipPairs F T b L h k (L+1) p A B out D hh gB (by omega) S
  have h2:=tick F T 2 h (stop b L) k A B out (by decide) hh S.good gB
  rw [S.right] at h2
  simp [spec,action,moveHead] at h2
  change iter f c _=_
  rw [show 2*L+5=2+2*(L+1)+1 by omega,iter,iter_add f c 2 (2*(L+1)),h0,h1]
  exact h2

#print axioms tick
#print axioms skipAll
end ATG.PaperII.PCMOutputSkip
