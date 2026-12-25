import PaperIIPCMConjunction

/-! Exact closed Boolean composition for the finite-control,
degree-one source fragment. Timeout behavior is preserved before
serial composition, so the larger compiled routine cannot resurrect
late acceptances. -/
namespace ATG.PaperII.PCMFiniteComposition
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure
open PCMBoolWord (drun frozen_drun)
abbrev Source := PCMFiniteClock.Source

theorem wrapper_terminal (S : Source) (F : Word) :
    let T := (F.length+2)^3
    (PCMFiniteClock.wrapper S).q≤(drun (PCMFiniteClock.wrapper S) F T T).state := by
  intro T
  have hb : 4*(F.length+2)≤T := by
    calc
      _ ≤ (F.length+2)^2*(F.length+2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2≤F.length+2 by omega) 2)
      _ = T := rfl
  have hT : F.length+2≤T := by omega
  have htime : 3*F.length+7≤T := by omega
  have hr := PCMFiniteClock.wrapperRun S F T hT
  have ht : (PCMFiniteClock.wrapper S).q≤(drun (PCMFiniteClock.wrapper S) F T (3*F.length+7)).state := by
    unfold drun
    rw [hr]
    split <;> simp [PCMDecisionCounter.cfg]
  have he := congrArg (fun u => drun (PCMFiniteClock.wrapper S) F T u)
    (show T=(3*F.length+7)+(T-(3*F.length+7)) by omega)
  change drun (PCMFiniteClock.wrapper S) F T T=
    drun (PCMFiniteClock.wrapper S) F T ((3*F.length+7)+(T-(3*F.length+7))) at he
  rw [he,frozen_drun _ _ _ _ _ ht]
  exact ht

def sourceRoutine (S : Source) : Routine :=
  PCMDecisionCounter.routine (PCMFiniteClock.sourceSpec S) 0

def conjunctionRoutine (P Q : Source) : Routine :=
  PCMDecisionTwin.routine (PCMConjunction.spec (PCMFiniteClock.wrapper P) (PCMFiniteClock.wrapper Q)) 4

theorem conjunction_rep (P Q : Source) :
    BRep (fun F => decisionValue (sourceRoutine P) (mark F) &&
      decisionValue (sourceRoutine Q) (mark F)) := by
  obtain ⟨r,hr⟩ :=
    PCMConjunction.conjunction_rep (PCMFiniteClock.wrapper P) (PCMFiniteClock.wrapper Q) 2 2
      (wrapper_terminal P) (wrapper_terminal Q)
  refine ⟨r,fun F => ?_⟩
  rw [hr]
  change (decisionValue (PCMDecisionCounter.routine (PCMFiniteClock.wrapper P) 2) (mark F) &&
      decisionValue (PCMDecisionCounter.routine (PCMFiniteClock.wrapper Q) 2) (mark F)) =
    (decisionValue (sourceRoutine P) (mark F) && decisionValue (sourceRoutine Q) (mark F))
  rw [PCMFiniteClock.clock_preserving,PCMFiniteClock.clock_preserving]
  rfl

def delay (k : Nat) (hk:0<k) : Source where
  q := k
  delta s _ := (s+1,1)
  pos := hk
  legal := by intro s a hs ha; simp; omega

def no : Source where
  q := 1
  delta _ _ := (2,1)
  pos := by decide
  legal := by intro s a hs ha; decide

def loop : Source where
  q := 1
  delta _ _ := (0,1)
  pos := by decide
  legal := by intro s a hs ha; decide

-- Actual native source and wrapper executions, not only semanticStep.
def check (S : Source) (F : Word) : Bool × Bool :=
  (decisionValue (sourceRoutine S) (mark F),
    decisionValue (PCMDecisionCounter.routine (PCMFiniteClock.wrapper S) 2) (mark F))

-- Timeout then exact-clock acceptance on length one, early reject, infinite loop.
#eval check (delay 3 (by decide)) []
#eval check (delay 3 (by decide)) [false]
#eval check no [true]
#eval check loop []

-- Actual table composition controls at sufficiently large physical horizon.
-- These call the native step repeatedly, including literal emitted marker.
def checkConjunction (P Q : Source) (F : Word) : Bool :=
  let p := PCMFiniteClock.wrapper P
  let q := PCMFiniteClock.wrapper Q
  let z := PCMConjunction.crun p q F 64 64
  z.state == (PCMConjunction.spec p q).q

def checkBoolWord (P : Source) (F : Word) : Word :=
  let z := PCMBoolWord.srun (PCMFiniteClock.wrapper P) F 64 64
  z.output

#eval checkConjunction (delay 3 (by decide)) (delay 2 (by decide)) []
#eval checkConjunction (delay 3 (by decide)) (delay 2 (by decide)) [false]
#eval checkConjunction (delay 2 (by decide)) no []
#eval checkBoolWord (delay 3 (by decide)) []
#eval checkBoolWord (delay 3 (by decide)) [false]

#print axioms wrapper_terminal
#print axioms conjunction_rep
end ATG.PaperII.PCMFiniteComposition
