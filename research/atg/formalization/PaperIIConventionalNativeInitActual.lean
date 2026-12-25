import PaperIIConventionalNativeInit
import PaperIIConventionalNativeController
import PaperIIPCMRawFrameChain
set_option maxHeartbeats 500000
namespace ATG.PaperII.ConventionalNativeInitActual
open PaperI.Native ConventionalNativeStacks ConventionalNativeController
open ConventionalNativeInit
open PNP.TM (TM initTape)
open PCMCutoff (iter)

/-- The initializer contract is discharged by the literal actual controller
rows, not by a selected oracle or an abstract tape initializer. -/
theorem rules {n:Nat}(M:TM n):Rules (spec M) (liveTag M.start):=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change 3<total n
    unfold total
    omega
  · intro u a b c d e hu
    rw [action_init _ _ _ _ _ _ _ _ (by decide)]
    simp [initAction,mk,show u≠3 by omega]
  · intro a b c d e
    rw [action_init _ _ _ _ _ _ _ _ (by decide)]
    rfl
  · intro bit a b c d e
    rw [action_init _ _ _ _ _ _ _ _ (by decide)]
    cases bit<;>rfl
  · intro bit u a b c d e
    cases bit<;>rw [action_init _ _ _ _ _ _ _ _ (by decide)]<;>rfl
  · intro a b c d e
    rw [action_init _ _ _ _ _ _ _ _ (by decide)]
    rfl

theorem actual_init {n:Nat}(M:TM n)(F:Word)(T:Nat)(hT:F.length≤T):
    iter (step .decision (some (PCMDecisionFull.code (spec M))) F)
      (initial .decision (some (PCMDecisionFull.code (spec M))) T) (3*F.length+3)=
      frame T (liveTag M.start (initTape F).head) 0 (initTape F).left (initTape F).right:=
  init_run (spec M) (liveTag M.start) (rules M) F T hT

/-- No earlier native stopping label can occur during initialization:
the genuine final initialization row is live. Terminal freezing alone
rules out an earlier halt. -/
theorem initialization_live {n:Nat}(M:TM n)(F:Word)(T j:Nat)(hT:F.length≤T)
    (hj:j≤3*F.length+3):
    (iter (step .decision (some (PCMDecisionFull.code (spec M))) F)
      (initial .decision (some (PCMDecisionFull.code (spec M))) T) j).state<(spec M).q:=by
  let C:=PCMDecisionFull.code (spec M)
  let c:=initial .decision (some C) T
  let f:=step .decision (some C) F
  let k:=3*F.length+3
  let z:=iter f c j
  have hfull:iter f c k=frame T (liveTag M.start (initTape F).head) 0 (initTape F).left (initTape F).right:=
    actual_init M F T hT
  have hLive:liveTag M.start (initTape F).head<C.q:=by
    have h:=(live_bounds M.start (initTape F).head).2
    change liveTag M.start (initTape F).head<total n
    unfold liveBase total at *;omega
  change z.state<C.q
  by_contra hn
  have hz:C.q≤z.state:=by omega
  have hfrozen:=PCMRawFrameChain.frozen_iter C F z hz (k-j)
  rw [show k=j+(k-j) by dsimp [k];omega,PCMCutoff.iter_add] at hfull
  change iter f z (k-j)=_ at hfull
  rw [hfrozen] at hfull
  rw [hfull] at hz
  exact (Nat.not_le_of_gt hLive) hz

#print axioms initialization_live

#print axioms rules
#print axioms actual_init
end ATG.PaperII.ConventionalNativeInitActual
