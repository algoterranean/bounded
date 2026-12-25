import PaperIIPCMEqualityWord

/-! Exact genuine unary timer for arbitrary fixed ordinary exponent d.
Two actual work tapes alternate roles. A multiplication stage copies every
source mark once per physical input position (including both end walls),
clears source on last rewind, then resets the heads for the next stage.
No hidden input length, exponentiation primitive, or assumed extra tape.
-/
namespace ATG.PaperII.PCMPolynomialClock
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMDecisionTwin
open PCMCutoff (iter iter_add iter_shift)
open PCMRight (tape tape_read tape_init tape_push tape_pop set_same)

def state (i phase : Nat) : Nat := 2+5*i+phase

def swap (r : Action) : Action :=
  ⟨r.dest,r.inputMove,r.write2,r.workMove2,r.write,r.workMove⟩

def phaseAction (i p a w v : Nat) : Action :=
  if p=0 then
    if w=1 then ⟨state i 0,1,w,2,1,2⟩
    else ⟨state i (if a=3 then 2 else 1),1,w,0,v,1⟩
  else if p=1 then
    if w=2 then ⟨state i 0,2,w,2,v,1⟩ else ⟨state i 1,1,w,0,v,1⟩
  else if p=2 then
    if w=2 then ⟨state i 3,1,w,2,v,1⟩ else ⟨state i 2,1,0,0,v,1⟩
  else if p=3 then
    if v=2 then ⟨state i 4,1,w,1,v,2⟩ else ⟨state i 3,1,w,1,v,0⟩
  else
    if a=0 then ⟨state (i+1) 0,1,w,1,v,1⟩ else ⟨state i 4,0,w,1,v,1⟩

def action (s a w v : Nat) : Action :=
  if s=0 then ⟨1,1,2,2,2,2⟩
  else if s=1 then ⟨2,1,1,1,v,1⟩
  else
    let i := (s-2)/5
    let p := (s-2)%5
    if i%2=0 then phaseAction i p a w v
    else swap (phaseAction i p a v w)

def actionLegal (q : Nat) (r : Action) : Prop :=
  r.dest≤q+1 ∧ r.inputMove<3 ∧ r.write<3 ∧ r.workMove<3 ∧ r.write2<3 ∧ r.workMove2<3

theorem swap_legal (q : Nat) (r : Action) :
    actionLegal q r → actionLegal q (swap r) := by
  intro h
  exact ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.2.1,h.2.2.2.1⟩

theorem phase_legal (d i p a w v : Nat) (hi:i<d) (hw:w<3) (hv:v<3) :
    actionLegal (state d 0) (phaseAction i p a w v) := by
  unfold phaseAction
  split
  · split
    · simp [actionLegal,state,hw]; omega
    · split <;> simp [actionLegal,state,hw,hv] <;> omega
  · split
    · split <;> simp [actionLegal,state,hw,hv] <;> omega
    · split
      · split <;> simp [actionLegal,state,hw,hv] <;> omega
      · split
        · split <;> simp [actionLegal,state,hw,hv] <;> omega
        · split <;> simp [actionLegal,state,hw,hv] <;> omega

def spec (d : Nat) : PCMDecisionTwin.Spec where
  q := state d 0
  action := action
  pos := by simp [state]
  legal := by
    intro s a w v hs ha hw hv
    change actionLegal (state d 0) (action s a w v)
    unfold action
    split
    · simp [actionLegal,state]
    · split
      · simp [actionLegal,state,hv]; omega
      · dsimp
        have hi : (s-2)/5<d := by unfold state at hs; omega
        split
        · exact phase_legal d _ _ _ _ _ hi hw hv
        · exact swap_legal _ _ (phase_legal d _ _ _ _ _ hi hv hw)

def oriented (i T s h k l : Nat) (src dst : List Nat) : Config :=
  if i%2=0 then cfg T s h k l src dst else cfg T s h l k dst src

theorem orientation_switch (i T s h k l : Nat) (src dst : List Nat) :
    oriented i T s h k l src dst=oriented (i+1) T s h l k dst src := by
  by_cases h : i%2=0
  · simp [oriented,h,show (i+1)%2≠0 by omega]
  · simp [oriented,h,show (i+1)%2=0 by omega]

theorem tick (d i p : Nat) (F : Word) (T h k l : Nat) (src dst : List Nat)
    (hi:i<d) (hp:p<5) (hw:src.getD k 0<3) (hv:dst.getD l 0<3) :
    step .decision (some (code (spec d))) F (oriented i T (state i p) h k l src dst)=
      let r:=phaseAction i p (inputSymbol F h) (src.getD k 0) (dst.getD l 0)
      oriented i T r.dest (moveInput F.length h r.inputMove)
        (moveHead k r.workMove) (moveHead l r.workMove2)
        (src.set k r.write) (dst.set l r.write2) := by
  have hs : state i p<(spec d).q := by simp [spec,state]; omega
  have h0 : state i p≠0 := by simp [state]
  have h1 : state i p≠1 := by simp [state]; omega
  have hd : (state i p-2)/5=i := by simp [state]; omega
  have hm : (state i p-2)%5=p := by simp [state]; omega
  by_cases he:i%2=0
  · simp only [oriented,he,if_true]
    rw [step_live _ _ _ _ _ _ _ _ _ hs hw hv]
    simp [spec,action,h0,h1,hd,hm,he]
  · simp only [oriented,he,if_false]
    rw [step_live _ _ _ _ _ _ _ _ _ hs hv hw]
    simp [spec,action,h0,h1,hd,hm,he,swap]

-- Initialization: true bottom markers on both tapes, then one source mark.
theorem initRun (d : Nat) (F : Word) (T : Nat) (hT:0<T) :
    iter (step .decision (some (code (spec d))) F)
      (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)) 2=
      oriented 0 T (state 0 0) 0 1 1 (tape T 1) (tape T 0) := by
  have h1 : step .decision (some (code (spec d))) F
    (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0))=
    cfg T 1 0 1 1 (tape T 0) (tape T 0) := by
    rw [step_live _ _ _ _ _ _ _ _ _ (by simp [spec,state]) (by simp) (by simp)]
    simp [spec,action,moveInput,moveHead,tape_init]
  have hzero : (tape T 0).getD 1 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  have h2 : step .decision (some (code (spec d))) F (cfg T 1 0 1 1 (tape T 0) (tape T 0))=
      oriented 0 T (state 0 0) 0 1 1 (tape T 1) (tape T 0) := by
    rw [step_live _ _ _ _ _ _ _ _ _ (by simp [spec,state];omega) (by rw [hzero];decide) (by rw [hzero];decide)]
    simp [spec,action,moveInput,moveHead,oriented,state,tape_push T 0 hT]
  simp only [iter]
  rw [h1,h2]

-- One forward copy of L source marks, starting with N target marks.
theorem copyStep (d i : Nat) (F : Word) (T h L N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hj:j<L) (hL:L<T) (hN:N+j<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 0) h (j+1) (N+j+1) (tape T L) (tape T (N+j)))=
      oriented i T (state i 0) h (j+2) (N+j+2) (tape T L) (tape T (N+j+1)) := by
  have hw : (tape T L).getD (j+1) 0=1 := by rw [tape_read _ _ _ (by omega)]; simp [show j+1≤L by omega]
  have hv : (tape T (N+j)).getD (N+j+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) (by rw [hv];decide)]
  have hs : (tape T L).set (j+1) 1=tape T L :=
    (congrArg (fun x=>(tape T L).set (j+1) x) hw.symm).trans (set_same _ _)
  rw [hw]
  simp [phaseAction,hs,moveInput,moveHead,Nat.min_eq_right hh,tape_push T (N+j) hN]

theorem copyRun (d i : Nat) (F : Word) (T h L N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hj:j≤L) (hL:L<T) (hN:N+j≤T) :
    iter (step .decision (some (code (spec d))) F)
      (oriented i T (state i 0) h 1 (N+1) (tape T L) (tape T N)) j=
      oriented i T (state i 0) h (j+1) (N+j+1) (tape T L) (tape T (N+j)) := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    rw [iter,ih (by omega) (by omega)]
    exact copyStep _ _ _ _ _ _ _ _ hi hh (by omega) hL (by omega)

theorem copyFinish (d i : Nat) (F : Word) (T h L N : Nat) (hi:i<d)
    (hh:h≤F.length+1) (hL:L<T) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 0) h (L+1) (N+1) (tape T L) (tape T N))=
      oriented i T (state i (if inputSymbol F h=3 then 2 else 1)) h L (N+1) (tape T L) (tape T N) := by
  have hw : (tape T L).getD (L+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  have hv : (tape T N).getD (N+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) (by rw [hv];decide)]
  have hs : (tape T L).set (L+1) 0=tape T L :=
    (congrArg (fun x=>(tape T L).set (L+1) x) hw.symm).trans (set_same _ _)
  rw [hw]
  simp [phaseAction,hs,moveInput,moveHead,Nat.min_eq_right hh]

-- Normal rewind preserves source markers; last rewind erases them.
theorem backStep (d i : Nat) (F : Word) (T h L N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hj:0<j) (hjL:j≤L) (hL:L≤T) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 1) h j (N+1) (tape T L) (tape T N))=
      oriented i T (state i 1) h (j-1) (N+1) (tape T L) (tape T N) := by
  have hw : (tape T L).getD j 0=1 := by rw [tape_read _ _ _ (by omega)]; simp [show j≠0 by omega,hjL]
  have hv : (tape T N).getD (N+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) (by rw [hv];decide)]
  have hs : (tape T L).set j 1=tape T L :=
    (congrArg (fun x=>(tape T L).set j x) hw.symm).trans (set_same _ _)
  rw [hw]
  simp [phaseAction,hs,moveInput,moveHead,Nat.min_eq_right hh]

theorem backRun (d i : Nat) (F : Word) (T h L N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hj:j≤L) (hL:L≤T) (hN:N<T) :
    iter (step .decision (some (code (spec d))) F)
      (oriented i T (state i 1) h j (N+1) (tape T L) (tape T N)) j=
      oriented i T (state i 1) h 0 (N+1) (tape T L) (tape T N) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iter_shift,backStep _ _ _ _ _ _ _ _ hi hh (by omega) (by omega) hL hN]
    exact ih (by omega)

theorem backFinish (d i : Nat) (F : Word) (T h L N : Nat)
    (hi:i<d) (hh:h≤F.length) (_hL:L≤T) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 1) h 0 (N+1) (tape T L) (tape T N))=
      oriented i T (state i 0) (h+1) 1 (N+1) (tape T L) (tape T N) := by
  have hw : (tape T L).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hv : (tape T N).getD (N+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) (by rw [hv];decide)]
  have hs : (tape T L).set 0 2=tape T L :=
    (congrArg (fun x=>(tape T L).set 0 x) hw.symm).trans (set_same _ _)
  rw [hw]
  simp [phaseAction,hs,moveInput,moveHead,Nat.min_eq_right hh]

theorem clearStep (d i : Nat) (F : Word) (T h N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hj:0<j) (hL:j≤T) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 2) h j (N+1) (tape T j) (tape T N))=
      oriented i T (state i 2) h (j-1) (N+1) (tape T (j-1)) (tape T N) := by
  have hw : (tape T j).getD j 0=1 := by rw [tape_read _ _ _ hL]; simp [show j≠0 by omega]
  have hv : (tape T N).getD (N+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) (by rw [hv];decide)]
  rw [hw]
  simp [phaseAction,moveInput,moveHead,Nat.min_eq_right hh,tape_pop T j hj hL]

theorem clearRun (d i : Nat) (F : Word) (T h N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hL:j≤T) (hN:N<T) :
    iter (step .decision (some (code (spec d))) F)
      (oriented i T (state i 2) h j (N+1) (tape T j) (tape T N)) j=
      oriented i T (state i 2) h 0 (N+1) (tape T 0) (tape T N) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iter_shift,clearStep _ _ _ _ _ _ _ hi hh (by omega) (by omega) hN]
    exact ih (by omega)

theorem clearFinish (d i : Nat) (F : Word) (T h N : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 2) h 0 (N+1) (tape T 0) (tape T N))=
      oriented i T (state i 3) h 1 (N+1) (tape T 0) (tape T N) := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hv : (tape T N).getD (N+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) (by rw [hv];decide)]
  have hs : (tape T 0).set 0 2=tape T 0 :=
    (congrArg (fun x=>(tape T 0).set 0 x) hw.symm).trans (set_same _ _)
  rw [hw]
  simp [phaseAction,hs,moveInput,moveHead,Nat.min_eq_right hh]

theorem dstStep (d i : Nat) (F : Word) (T h N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hj:0<j) (hjL:j≤N+1) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 3) h 1 j (tape T 0) (tape T N))=
      oriented i T (state i 3) h 1 (j-1) (tape T 0) (tape T N) := by
  have hw : (tape T 0).getD 1 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  have hv : (tape T N).getD j 0<3 := by
    rw [tape_read _ _ _ (by omega),if_neg (show j≠0 by omega)]
    split <;> decide
  have hne : (tape T N).getD j 0≠2 := by rw [tape_read _ _ _ (by omega)]; simp [show j≠0 by omega]; split <;> decide
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) hv]
  simp only [phaseAction,show ¬3=0 by decide,show ¬3=1 by decide,show ¬3=2 by decide,if_false,if_true,if_neg hne]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem dstRun (d i : Nat) (F : Word) (T h N j : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hj:j≤N+1) (hN:N<T) :
    iter (step .decision (some (code (spec d))) F)
      (oriented i T (state i 3) h 1 j (tape T 0) (tape T N)) j=
      oriented i T (state i 3) h 1 0 (tape T 0) (tape T N) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iter_shift,dstStep _ _ _ _ _ _ _ hi hh (by omega) (by omega) hN]
    exact ih (by omega)

theorem dstFinish (d i : Nat) (F : Word) (T h N : Nat)
    (hi:i<d) (hh:h≤F.length+1) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 3) h 1 0 (tape T 0) (tape T N))=
      oriented i T (state i 4) h 1 1 (tape T 0) (tape T N) := by
  have hw : (tape T 0).getD 1 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  have hv : (tape T N).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) (by rw [hv];decide)]
  have hs : (tape T N).set 0 2=tape T N :=
    (congrArg (fun x=>(tape T N).set 0 x) hv.symm).trans (set_same _ _)
  rw [hv]
  simp [phaseAction,hs,moveInput,moveHead,Nat.min_eq_right hh]

theorem inputStep (d i : Nat) (F : Word) (T h N : Nat)
    (hi:i<d) (hh:0<h) (hF:h≤F.length+1) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 4) h 1 1 (tape T 0) (tape T N))=
      oriented i T (state i 4) (h-1) 1 1 (tape T 0) (tape T N) := by
  have hw : (tape T 0).getD 1 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  have hv : (tape T N).getD 1 0<3 := by rw [tape_read _ _ _ (by omega)]; simp; split <;> decide
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) hv]
  simp [phaseAction,PCMFiniteClock.input_nonleft hh,moveInput,moveHead,
    Nat.min_eq_right (show h-1≤F.length+1 by omega)]

theorem inputRun (d i : Nat) (F : Word) (T h N : Nat)
    (hi:i<d) (hF:h≤F.length+1) (hN:N<T) :
    iter (step .decision (some (code (spec d))) F)
      (oriented i T (state i 4) h 1 1 (tape T 0) (tape T N)) h=
      oriented i T (state i 4) 0 1 1 (tape T 0) (tape T N) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [iter_shift,inputStep _ _ _ _ _ _ hi (by omega) (by omega) hN]
    exact ih (by omega)

theorem inputFinish (d i : Nat) (F : Word) (T N : Nat) (hi:i<d) (hN:N<T) :
    step .decision (some (code (spec d))) F
      (oriented i T (state i 4) 0 1 1 (tape T 0) (tape T N))=
      oriented (i+1) T (state (i+1) 0) 0 1 1 (tape T N) (tape T 0) := by
  have hw : (tape T 0).getD 1 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  have hv : (tape T N).getD 1 0<3 := by rw [tape_read _ _ _ (by omega)]; simp; split <;> decide
  rw [tick _ _ _ _ _ _ _ _ _ _ hi (by decide) (by rw [hw];decide) hv]
  simp [phaseAction,inputSymbol,moveInput,moveHead]
  exact orientation_switch _ _ _ _ _ _ _ _

def runStep (d : Nat) (F : Word) : Config→Config :=
  step .decision (some (code (spec d))) F

theorem normalPass (d i : Nat) (F : Word) (T h L N : Nat)
    (hi:i<d) (hh:h≤F.length) (hL:L<T) (hN:N+L<T) :
    iter (runStep d F)
      (oriented i T (state i 0) h 1 (N+1) (tape T L) (tape T N)) (2*L+2) =
      oriented i T (state i 0) (h+1) 1 (N+L+1) (tape T L) (tape T (N+L)) := by
  let f:=runStep d F
  let c:=oriented i T (state i 0) h 1 (N+1) (tape T L) (tape T N)
  have hcopy := copyRun d i F T h L N L hi (by omega) (by omega) hL (by omega)
  have hfinish := copyFinish d i F T h L (N+L) hi (by omega) hL hN
  have hfin : step .decision (some (code (spec d))) F
      (oriented i T (state i 0) h (L+1) (N+L+1) (tape T L) (tape T (N+L))) =
      oriented i T (state i 1) h L (N+L+1) (tape T L) (tape T (N+L)) := by
    simpa [PCMFiniteClock.input_nonwall hh] using hfinish
  have hback := backRun d i F T h L (N+L) L hi (by omega) (by omega) (by omega) hN
  have hend := backFinish d i F T h L (N+L) hi hh (by omega) hN
  have h1 : iter f c (L+1)=oriented i T (state i 1) h L (N+L+1) (tape T L) (tape T (N+L)) := by
    rw [iter]
    change f (iter (step .decision (some (code (spec d))) F) _ L)=_
    rw [hcopy]; exact hfin
  have h2 : iter f c (L+1+L)=oriented i T (state i 1) h 0 (N+L+1) (tape T L) (tape T (N+L)) := by
    rw [iter_add f c (L+1) L,h1]
    exact hback
  change iter f c _ = _
  rw [show 2*L+2=(L+1+L)+1 by omega,iter,h2]
  exact hend

theorem normalPasses (d i : Nat) (F : Word) (T L j : Nat)
    (hi:i<d) (hj:j≤F.length+1) (hL:L<T) (hN:j*L<T) :
    iter (runStep d F)
      (oriented i T (state i 0) 0 1 1 (tape T L) (tape T 0)) (j*(2*L+2)) =
      oriented i T (state i 0) j 1 (j*L+1) (tape T L) (tape T (j*L)) := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have hN' : j*L<T := by rw [Nat.succ_mul] at hN; omega
    rw [Nat.succ_mul j (2*L+2),iter_add,ih (by omega) hN']
    have hpass := normalPass d i F T j L (j*L) hi (by omega) hL (by rw [Nat.succ_mul] at hN; exact hN)
    simpa [Nat.succ_mul] using hpass

theorem lastPass (d i : Nat) (F : Word) (T L N : Nat)
    (hi:i<d) (hL:L<T) (hN:N+L<T) :
    iter (runStep d F)
      (oriented i T (state i 0) (F.length+1) 1 (N+1) (tape T L) (tape T N)) (2*L+2)=
      oriented i T (state i 3) (F.length+1) 1 (N+L+1) (tape T 0) (tape T (N+L)) := by
  let h:=F.length+1
  let f:=runStep d F
  let c:=oriented i T (state i 0) h 1 (N+1) (tape T L) (tape T N)
  have hcopy := copyRun d i F T h L N L hi (by omega) (by omega) hL (by omega)
  have hfinish := copyFinish d i F T h L (N+L) hi (by omega) hL hN
  have hfin : f (oriented i T (state i 0) h (L+1) (N+L+1) (tape T L) (tape T (N+L))) =
      oriented i T (state i 2) h L (N+L+1) (tape T L) (tape T (N+L)) := by
    simpa [f,runStep,h,PCMRight.wall_at] using hfinish
  have hb:=clearRun d i F T h (N+L) L hi (by omega) (by omega) hN
  have he:=clearFinish d i F T h (N+L) hi (by omega) hN
  have h1 : iter f c (L+1)=oriented i T (state i 2) h L (N+L+1) (tape T L) (tape T (N+L)) := by
    rw [iter]
    change f (iter (step .decision (some (code (spec d))) F) _ L)=_
    rw [hcopy]; exact hfin
  have h2 : iter f c (L+1+L)=oriented i T (state i 2) h 0 (N+L+1) (tape T 0) (tape T (N+L)) := by
    rw [iter_add f c (L+1) L,h1]
    exact hb
  change iter f c _ = _
  rw [show 2*L+2=(L+1+L)+1 by omega,iter,h2]
  exact he

theorem finishStage (d i : Nat) (F : Word) (T N : Nat)
    (hi:i<d) (hN:N<T) :
    iter (runStep d F)
      (oriented i T (state i 3) (F.length+1) 1 (N+1) (tape T 0) (tape T N)) (N+F.length+4)=
      oriented (i+1) T (state (i+1) 0) 0 1 1 (tape T N) (tape T 0) := by
  let h:=F.length+1
  let f:=runStep d F
  let c:=oriented i T (state i 3) h 1 (N+1) (tape T 0) (tape T N)
  have hd:=dstRun d i F T h N (N+1) hi (by omega) (by omega) hN
  have he:=dstFinish d i F T h N hi (by omega) hN
  have hr:=inputRun d i F T h N hi (by omega) hN
  have hf:=inputFinish d i F T N hi hN
  have h1 : iter f c (N+1+1)=oriented i T (state i 4) h 1 1 (tape T 0) (tape T N) := by
    rw [iter]
    change f (iter (step .decision (some (code (spec d))) F) _ (N+1))=_
    rw [hd]; exact he
  have h2 : iter f c (N+1+1+h)=oriented i T (state i 4) 0 1 1 (tape T 0) (tape T N) := by
    rw [iter_add f c (N+1+1) h,h1]; exact hr
  change iter f c _ = _
  rw [show N+F.length+4=(N+1+1+h)+1 by dsimp [h]; omega,iter,h2]
  exact hf

def stageTime (b L : Nat) : Nat := b*(2*L+2)+b*L+b+2

theorem stageRun (d i : Nat) (F : Word) (T L : Nat)
    (hi:i<d) (hL:L<T) (hN:(F.length+2)*L<T) :
    iter (runStep d F)
      (oriented i T (state i 0) 0 1 1 (tape T L) (tape T 0))
      (stageTime (F.length+2) L)=
      oriented (i+1) T (state (i+1) 0) 0 1 1 (tape T ((F.length+2)*L)) (tape T 0) := by
  let b:=F.length+2
  let f:=runStep d F
  let c:=oriented i T (state i 0) 0 1 1 (tape T L) (tape T 0)
  have hp : (F.length+1)*L<T := by rw [show F.length+2=F.length+1+1 by omega,Nat.add_mul] at hN; omega
  have hnorm:=normalPasses d i F T L (F.length+1) hi (by omega) hL hp
  have hlast:=lastPass d i F T L ((F.length+1)*L) hi hL (by
    rw [show F.length+2=F.length+1+1 by omega,Nat.add_mul,Nat.one_mul] at hN; exact hN)
  have hlast' : iter f
      (oriented i T (state i 0) (F.length+1) 1 ((F.length+1)*L+1) (tape T L) (tape T ((F.length+1)*L)))
      (2*L+2)= oriented i T (state i 3) (F.length+1) 1 (b*L+1) (tape T 0) (tape T (b*L)) := by
    simpa [b,show (F.length+2)*L=(F.length+1)*L+L by
      rw [show F.length+2=F.length+1+1 by omega,Nat.add_mul,Nat.one_mul]] using hlast
  have hmid : iter f c (b*(2*L+2))=
      oriented i T (state i 3) (F.length+1) 1 (b*L+1) (tape T 0) (tape T (b*L)) := by
    rw [show b*(2*L+2)=(F.length+1)*(2*L+2)+(2*L+2) by dsimp [b]; rw [show F.length+2=F.length+1+1 by omega,Nat.add_mul,Nat.one_mul],
      iter_add,hnorm,hlast']
  have hfin:=finishStage d i F T (b*L) hi hN
  change iter f c _ = _
  rw [show stageTime (F.length+2) L=b*(2*L+2)+(b*L+F.length+4) by dsimp [stageTime,b]; omega,
    iter_add,hmid]
  exact hfin

def elapsed (b : Nat) : Nat→Nat
  | 0 => 2
  | j+1 => elapsed b j+stageTime b (b^j)

theorem allStages (d i : Nat) (F : Word) (T : Nat) (hi:i≤d) (hT:(F.length+2)^i<T) :
    iter (runStep d F) (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0))
      (elapsed (F.length+2) i)=
      oriented i T (state i 0) 0 1 1 (tape T ((F.length+2)^i)) (tape T 0) := by
  induction i with
  | zero => simpa [elapsed,runStep] using initRun d F T (by simp at hT;omega)
  | succ i ih =>
    have hp : (F.length+2)^i<T := by
      have hm : (F.length+2)^i≤(F.length+2)^(i+1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [elapsed,iter_add,ih (by omega) hp]
    have hn : (F.length+2)*(F.length+2)^i<T := by
      simpa [Nat.pow_succ,Nat.mul_comm] using hT
    have hr:=stageRun d i F T ((F.length+2)^i) (by omega) hp hn
    simpa [Nat.pow_succ,Nat.mul_comm] using hr

theorem stageTime_bound (b L : Nat) (hb:2≤b) (hL:0<L) :
    stageTime b L≤7*(b*L) := by
  have hBL : b≤b*L := Nat.le_mul_of_pos_right _ hL
  rw [stageTime,Nat.mul_add,show b*(2*L)=2*(b*L) by ac_rfl,show b*2=2*b by omega]
  omega

theorem elapsed_bound (b d : Nat) (hb:2≤b) :
    elapsed b d≤2+7*d*b^d := by
  induction d with
  | zero => simp [elapsed]
  | succ d ih =>
    have hp : 0<b^d := Nat.pow_pos (by omega)
    have ht := stageTime_bound b (b^d) hb hp
    have hpow : b^d≤b^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 7*d*b^d≤7*d*b^(d+1) := Nat.mul_le_mul_left _ hpow
    have hs : b*b^d=b^(d+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [hs] at ht
    rw [elapsed]
    have he : 7*(d+1)*b^(d+1)=7*d*b^(d+1)+7*b^(d+1) := by rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    rw [he]
    omega

theorem horizon_bound (b d : Nat) (hb:2≤b) :
    elapsed b d≤b^(2*d+4) ∧ b^d<b^(2*d+4) := by
  have hp : 0<b^d := Nat.pow_pos (by omega)
  have h2 : 0<2^d := Nat.pow_pos (by decide)
  have hd : d≤2^d := by
    clear hp h2
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.pow_succ]
      have hd0 : 0<2^d := Nat.pow_pos (by decide)
      omega
  have hC : 7*d+2≤16*2^d := by omega
  have hC' : 16*2^d≤b^(d+4) := by
    rw [show 16*2^d=2^(d+4) from by rw [Nat.pow_add,Nat.mul_comm]]
    exact Nat.pow_le_pow_left hb _
  have hbound := elapsed_bound b d hb
  have htwo : 2≤2*b^d := by omega
  have hbig : (7*d+2)*b^d≤b^(d+4)*b^d := Nat.mul_le_mul_right _ (hC.trans hC')
  have he : b^(d+4)*b^d=b^(2*d+4) := by rw [←Nat.pow_add]; congr 1; omega
  have hless : b^d<b^(2*d+4) := by
    have h1 : b^d<b^(d+1) := by
      rw [Nat.pow_succ]
      have hmul : b^d*2≤b^d*b := Nat.mul_le_mul_left _ hb
      omega
    have h2' : b^(d+1)≤b^(2*d+4) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h1.trans_le h2'
  refine ⟨?_,hless⟩
  rw [he,Nat.add_mul] at hbig
  omega

/-- Actual exact timer after a fixed polynomial budget from real origin.
One tape holds the literal unary length b^d, the other only its bottom
marker. Both physical heads are at the first data cell, input at origin.
At this point the native state is terminal; callers splice before that
state's dispatch, not by assuming simultaneous source simulation. -/
theorem exact_clock (d : Nat) (F : Word) :
    let b:=F.length+2
    let T:=b^(2*d+4)
    iter (runStep d F) (initial .decision (some (code (spec d))) T)
      (elapsed b d)=oriented d T (spec d).q 0 1 1 (tape T (b^d)) (tape T 0) ∧
      elapsed b d≤T := by
  intro b T
  obtain ⟨hbound,hT⟩:=horizon_bound b d (by dsimp [b];omega)
  refine ⟨?_,hbound⟩
  rw [initial_cfg]
  exact allStages d d F T (by omega) hT

#print axioms tick
#print axioms initRun
#print axioms copyRun
#print axioms backRun
#print axioms clearRun
#print axioms dstRun
#print axioms inputRun
#print axioms inputFinish
#print axioms stageRun
#print axioms allStages
#print axioms elapsed_bound
#print axioms horizon_bound
#print axioms exact_clock
end ATG.PaperII.PCMPolynomialClock
