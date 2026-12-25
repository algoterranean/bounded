import PaperIIPCMFiveWrites

/-! Actual physical backward sweep of one packed virtual sector.
Starting at its right boundary, the one-work head traverses the
flag/data pairs in reverse; only flag positions can terminate the
sweep. It cannot mistake a trit-2 data cell for the boundary.
Offset matching permits literal finite-table linking. -/
namespace ATG.PaperII.PCMBackSector
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)

def backward (p z : Nat) : Action :=
  if p=0 then ⟨1,1,z,0⟩
  else if p=1 then ⟨2,1,z,0⟩
  else if p=2 then if z=2 then ⟨3,1,z,1⟩ else ⟨1,1,z,0⟩
  else ⟨p,1,z,1⟩

structure BackAt (P : PCMDecisionCounter.Spec) (o : Nat) : Prop where
  room:o+4≤P.q
  rules:∀ p a z,p<3→a<4→z<3→P.action (o+p) a z=shifted o (backward p z)

theorem tick (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackAt P o)
    (F : Word) (T p x k : Nat) (A : List Nat) (hp:p<3)
    (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code P)) F (cfg T (o+p) x k A)=
      let r:=backward p (A.getD k 0)
      cfg T (o+r.dest) x (moveHead k r.workMove) A := by
  have hw:=read_good A k hA
  have hs:o+p<P.q:=by have:=R.room;omega
  rw [step_live _ _ _ _ _ _ _ hs hw,R.rules p _ _ hp (inputSymbol_bound _ _) hw]
  have he : ∀ p z,p<3→(backward p z).write=z ∧ (backward p z).inputMove=1 := by
    intro p z hp
    have hc:p=0 ∨ p=1 ∨ p=2:=by omega
    rcases hc with rfl|rfl|rfl <;> simp [backward]; by_cases h:z=2 <;> simp [h]
  obtain ⟨hw',hi'⟩:=he p (A.getD k 0) hp
  simp only [shifted,hw',hi',PCMRight.set_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem start (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackAt P o)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T o x (stop b L) A) 2=
      cfg T (o+2) x (flag b L) A := by
  have h0:=tick P o R F T 0 x (stop b L) A (by decide) hh H.good
  have h1:=tick P o R F T 1 x (cell b L) A (by decide) hh H.good
  have e0 : step .decision (some (code P)) F (cfg T o x (stop b L) A)=
      cfg T (o+1) x (cell b L) A := by
    simpa [backward,moveHead,stop,flag,cell,show b+2*(L+1)+2-1=b+2*L+3 by omega] using h0
  have e1 : step .decision (some (code P)) F (cfg T (o+1) x (cell b L) A)=
      cfg T (o+2) x (flag b L) A := by simpa [backward,moveHead,flag,cell] using h1
  simp only [iter]; rw [e0,e1]

theorem back_step (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackAt P o)
    (F : Word) (T x b L h j : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hj:j<L) :
    iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b (j+1)) A) 2=
      cfg T (o+2) x (flag b j) A := by
  have h0:=tick P o R F T 2 x (flag b (j+1)) A (by decide) hh H.good
  have h1:=tick P o R F T 1 x (cell b j) A (by decide) hh H.good
  have hz:A.getD (flag b (j+1)) 0≠2 := by rw [H.flags _ (by omega)];split <;> decide
  simp only [backward,show ¬2=0 by decide,show ¬2=1 by decide,if_false,if_true,if_neg hz] at h0
  have e0 : step .decision (some (code P)) F (cfg T (o+2) x (flag b (j+1)) A)=
      cfg T (o+1) x (cell b j) A := by
    simpa [moveHead,flag,cell,show b+2*(j+1)+2-1=b+2*j+3 by omega] using h0
  have e1 : step .decision (some (code P)) F (cfg T (o+1) x (cell b j) A)=
      cfg T (o+2) x (flag b j) A := by simpa [backward,moveHead,flag,cell] using h1
  simp only [iter]; rw [e0,e1]

theorem back_run (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackAt P o)
    (F : Word) (T x b L h j : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hj:j≤L) :
    iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b j) A) (2*j)=
      cfg T (o+2) x (flag b 0) A := by
  induction j with
  | zero=>rfl
  | succ j ih =>
    rw [show 2*(j+1)=2+2*j by omega,iter_add,back_step P o R F T x b L h j A D H hh (by omega)]
    exact ih (by omega)

theorem finish (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackAt P o)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b 0) A) 3=
      cfg T (o+3) x b A := by
  have h0:=tick P o R F T 2 x (b+2) A (by decide) hh H.good
  have h1:=tick P o R F T 1 x (b+1) A (by decide) hh H.good
  have h2:=tick P o R F T 2 x b A (by decide) hh H.good
  have hz:A.getD (b+2) 0≠2 := by
    change A.getD (flag b 0) 0≠2
    rw [H.flags _ (by omega)];split <;> decide
  rw [H.left] at h2
  simp only [backward,show ¬2=0 by decide,show ¬2=1 by decide,if_false,if_true,if_neg hz] at h0
  have e0 : step .decision (some (code P)) F (cfg T (o+2) x (b+2) A)=
      cfg T (o+1) x (b+1) A := by simpa [moveHead] using h0
  have e1 : step .decision (some (code P)) F (cfg T (o+1) x (b+1) A)=
      cfg T (o+2) x b A := by simpa [backward,moveHead] using h1
  have e2 : step .decision (some (code P)) F (cfg T (o+2) x b A)=
      cfg T (o+3) x b A := by simpa [backward,moveHead] using h2
  simp only [iter,flag,Nat.mul_zero,Nat.add_zero]; rw [e0,e1,e2]

theorem rewindSector (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackAt P o)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T o x (stop b L) A) (2*L+5)=
      cfg T (o+3) x b A := by
  rw [show 2*L+5=(2+2*L)+3 by omega,iter_add,iter_add,
    start P o R F T x b L h A D H hh,back_run P o R F T x b L h L A D H hh (by omega)]
  exact finish _ _ R _ _ _ _ _ _ _ _ H hh

#print axioms rewindSector
end ATG.PaperII.PCMBackSector
