import PaperIIConventionalNativeController

/-! Actual native stack motion and synchronized source step realization.
The first physical step pops one stack and advances opposite head; the
second step writes into that real free top cell. A stay uses one step. -/
set_option maxHeartbeats 500000
namespace ATG.PaperII.ConventionalNativeStackSteps
open PaperI.Native PCMDecisionFull PCMClockSplice ConventionalNativeStacks ConventionalNativeController
open PNP.TM
open PCMCutoff (iter iter_add)

def tick {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word):PaperI.Native.Config→PaperI.Native.Config:=
  step .decision (some (code (spec M))) F

theorem live_lt {n:Nat}(q:Fin n)(h:Sym):liveTag q h<total n:=by
  have:=(live_bounds q h).2
  unfold liveBase total at *;omega

theorem frame_step {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word)(T:Nat)
    (q:Fin n)(h:Sym)(L R:List Sym):
    tick M F (frame T (liveTag q h) 0 L R)=
      let r:=runAction M q h
        ((track T high L).getD L.length 0) ((track T low L).getD L.length 0)
        ((track T high R).getD R.length 0) ((track T low R).getD R.length 0)
        ((zeroTape T).getD 0 0)
      PCMDecisionFull.cfg r.dest (moveInput F.length 0 r.inputMove)
        (moveHead L.length r.move1) (moveHead L.length r.move2)
        (moveHead R.length r.move3) (moveHead R.length r.move4) (moveHead 0 r.move5)
        ((track T high L).set L.length r.write1) ((track T low L).set L.length r.write2)
        ((track T high R).set R.length r.write3) ((track T low R).set R.length r.write4)
        ((zeroTape T).set 0 r.write5):=by
  unfold tick frame
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (live_lt q h)
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _)),action_live]

theorem left_first {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word)(T:Nat)
    (q:Fin n)(h:Sym)(L R:List Sym)(hL:L.length≤T)
    (hm:(M.transition q h).move=.left):
    tick M F (frame T (liveTag q h) 0 L R)=
      leftPending T (pendTag n q h (L.headD .blank)) 0 L.tail R:=by
  rw [frame_step]
  simp only [runAction,hm,mk,decoded_top,moveInput,moveHead,Nat.min_zero,Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel,
    track_pop _ _ _ hL,track_preserve,PCMRight.set_same,leftPending,List.length_tail]
  rfl

theorem right_first {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word)(T:Nat)
    (q:Fin n)(h:Sym)(L R:List Sym)(hR:R.length≤T)
    (hm:(M.transition q h).move=.right):
    tick M F (frame T (liveTag q h) 0 L R)=
      rightPending T (pendTag n q h (R.headD .blank)) 0 L R.tail:=by
  rw [frame_step]
  simp only [runAction,hm,mk,decoded_top,moveInput,moveHead,Nat.min_zero,Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel,
    track_pop _ _ _ hR,track_preserve,PCMRight.set_same,rightPending,List.length_tail]
  rfl

theorem stay_step {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word)(T:Nat)
    (q:Fin n)(h:Sym)(L R:List Sym)(hm:(M.transition q h).move=.stay):
    tick M F (frame T (liveTag q h) 0 L R)=
      frame T (tag n (M.transition q h).nextState (M.transition q h).write) 0 L R:=by
  rw [frame_step]
  simp only [runAction,hm,mk,moveInput,moveHead,Nat.min_zero,Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel,
    track_preserve,PCMRight.set_same,frame]
  rfl

theorem left_second {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word)(T:Nat)
    (q:Fin n)(old new:Sym)(L R:List Sym)(hR:R.length<T)
    (hm:(M.transition q old).move=.left):
    tick M F (leftPending T (pendTag n q old new) 0 L R)=
      frame T (tag n (M.transition q old).nextState new) 0 L ((M.transition q old).write::R):=by
  unfold tick leftPending
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pend_bounds n q old new).2
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _)),action_pending]
  simp only [pendingAction,hm,mk,frame,moveInput,moveHead,Nat.min_zero,Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel,
    track_preserve,PCMRight.set_same,track_push _ _ _ _ hR,List.length_cons]
  rfl

theorem right_second {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word)(T:Nat)
    (q:Fin n)(old new:Sym)(L R:List Sym)(hL:L.length<T)
    (hm:(M.transition q old).move=.right):
    tick M F (rightPending T (pendTag n q old new) 0 L R)=
      frame T (tag n (M.transition q old).nextState new) 0 ((M.transition q old).write::L) R:=by
  unfold tick rightPending
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pend_bounds n q old new).2
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _)),action_pending]
  simp only [pendingAction,hm,mk,frame,moveInput,moveHead,Nat.min_zero,Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel,
    track_preserve,PCMRight.set_same,track_push _ _ _ _ hL,List.length_cons]
  rfl

/-- Genuine exact source simulation at every live conventional config;
one or two native transitions, including the actual terminal verdict. -/
theorem step_sim {n:Nat}(M:PNP.TM.TM n)(F:ATG.PaperII.Word)(T:Nat)
    (c:PNP.TM.Config n)(q:Fin n)(hc:c.state=.running q)
    (hL:c.tape.left.length<T)(hR:c.tape.right.length<T):
    ∃ u:Nat,1≤u∧u≤2∧iter (tick M F) (embed T c) u=embed T (PNP.TM.step M c):=by
  rcases c with ⟨s,⟨L,h,R⟩⟩
  change s=.running q at hc
  subst s
  let r:=M.transition q h
  change L.length<T at hL
  change R.length<T at hR
  cases hm:r.move with
  | stay=>
    refine ⟨1,by decide,by decide,?_⟩
    change tick M F (frame T (liveTag q h) 0 L R)=_
    rw [stay_step _ _ _ _ _ _ _ hm]
    simp [embed,PNP.TM.step,PNP.TM.Tape.read,PNP.TM.Tape.write,PNP.TM.applyMove,hm,r]
  | left=>
    refine ⟨2,by decide,by decide,?_⟩
    change tick M F (tick M F (frame T (liveTag q h) 0 L R))=_
    rw [left_first _ _ _ _ _ _ _ (by omega) hm,left_second _ _ _ _ _ _ _ _ hR hm]
    cases L <;> simp [embed,PNP.TM.step,PNP.TM.Tape.read,PNP.TM.Tape.write,PNP.TM.applyMove,
      PNP.TM.Tape.moveLeft,hm,r]
  | right=>
    refine ⟨2,by decide,by decide,?_⟩
    change tick M F (tick M F (frame T (liveTag q h) 0 L R))=_
    rw [right_first _ _ _ _ _ _ _ (by omega) hm,right_second _ _ _ _ _ _ _ _ hL hm]
    cases R <;> simp [embed,PNP.TM.step,PNP.TM.Tape.read,PNP.TM.Tape.write,PNP.TM.applyMove,
      PNP.TM.Tape.moveRight,hm,r]

#print axioms frame_step
#print axioms left_first
#print axioms right_first
#print axioms stay_step
#print axioms left_second
#print axioms right_second
#print axioms step_sim
end ATG.PaperII.ConventionalNativeStackSteps
