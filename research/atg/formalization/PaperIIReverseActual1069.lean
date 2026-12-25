import PaperIIReverseClock1069
import PaperIIConventionalNativeStackSteps
import PaperIIConventionalNativeInitActual
/-! Actual assembled reverse compiler: every fixed conventional
bi-infinite one-tape TM is represented by one native legal five-work
table. The actual four-track machine initializes its true origin,
then spends one or two native moves per conventional move.
No arbitrary oracle state, table, or trace is used. -/
set_option maxHeartbeats 1500000
namespace ATG.PaperII.ReverseActual1069
open PaperI.Native Loader FairProducer
open PCMCutoff (iter iter_add)
open ConventionalNativeController ConventionalNativeStackSteps ConventionalNativeInitActual
open ReverseClock1069 StandardNativeDecision ConventionalNPBridge
open PNP.Complexity
noncomputable section

theorem iter_same (f:Config→Config)(c:Config)(k:Nat):iter f c k=iterate f c k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>change f (iter f c k)=f (iterate f c k);rw [ih]

theorem step_left_bound {n:Nat}(M:PNP.TM.TM n)(c:PNP.TM.Config n):
    (PNP.TM.step M c).tape.left.length≤c.tape.left.length+1:=by
  cases hs:c.state
  · rename_i q
    unfold PNP.TM.step;rw [hs]
    simp only [PNP.TM.Tape.read,PNP.TM.applyMove]
    split
    · unfold PNP.TM.Tape.moveLeft PNP.TM.Tape.write
      split <;> simp_all <;> omega
    · unfold PNP.TM.Tape.moveRight PNP.TM.Tape.write
      split <;> simp_all <;> omega
    · simp [PNP.TM.Tape.write]
  · simp [PNP.TM.step,hs]

theorem step_right_bound {n:Nat}(M:PNP.TM.TM n)(c:PNP.TM.Config n):
    (PNP.TM.step M c).tape.right.length≤c.tape.right.length+1:=by
  cases hs:c.state
  · rename_i q
    unfold PNP.TM.step;rw [hs]
    simp only [PNP.TM.Tape.read,PNP.TM.applyMove]
    split
    · unfold PNP.TM.Tape.moveLeft PNP.TM.Tape.write
      split <;> simp_all <;> omega
    · unfold PNP.TM.Tape.moveRight PNP.TM.Tape.write
      split <;> simp_all <;> omega
    · simp [PNP.TM.Tape.write]
  · simp [PNP.TM.step,hs]

theorem source_stack_bounds {n:Nat}(M:PNP.TM.TM n)(F:PaperI.Native.Bits)(k:Nat):
    (PNP.TM.steps M (PNP.TM.initConfig M F) k).tape.left.length≤F.length+k ∧
    (PNP.TM.steps M (PNP.TM.initConfig M F) k).tape.right.length≤F.length+k:=by
  induction k with
  | zero=>cases F <;> simp [PNP.TM.steps,PNP.TM.initConfig,PNP.TM.initTape]
  | succ k ih=>
    have hL:=step_left_bound M (PNP.TM.steps M (PNP.TM.initConfig M F) k)
    have hR:=step_right_bound M (PNP.TM.steps M (PNP.TM.initConfig M F) k)
    rw [PNP.TM.steps_succ]
    omega

theorem initialized_sim {n:Nat}(M:PNP.TM.TM n)(F:PaperI.Native.Bits)(T:Nat)(hT:F.length≤T):
    iter (tick M F) (initial .decision (some (PCMDecisionFull.code (spec M))) T) (3*F.length+3)=
      embed T (PNP.TM.initConfig M F):=by
  exact actual_init M F T hT

/-- Exact embedding after k conventional steps at a real native time
bounded by init clock plus twice k. If the conventional machine already
halted the exact embedded terminal is preserved and needs no extra
moves; otherwise the source simulation consumes one or two real ticks. -/
theorem simulate_prefix {n:Nat}(M:PNP.TM.TM n)(F:PaperI.Native.Bits)(T k:Nat)(hT:F.length+k<T):
    ∃ t, t≤3*F.length+3+2*k ∧
    iter (tick M F) (initial .decision (some (PCMDecisionFull.code (spec M))) T) t=
      embed T (PNP.TM.steps M (PNP.TM.initConfig M F) k):=by
  induction k with
  | zero=>
    exact ⟨3*F.length+3,by omega,initialized_sim M F T (by omega)⟩
  | succ k ih=>
    obtain ⟨t,ht,he⟩:=ih (by omega)
    let c:=PNP.TM.steps M (PNP.TM.initConfig M F) k
    have hb:=source_stack_bounds M F k
    have hL:c.tape.left.length<T:=by dsimp [c];omega
    have hR:c.tape.right.length<T:=by dsimp [c];omega
    cases hs:c.state with
    | halted h=>
      refine ⟨t,by omega,?_⟩
      have hC:PNP.TM.step M c=c:=by simp [PNP.TM.step,hs]
      rw [PNP.TM.steps_succ]
      change iter _ _ _=embed T (PNP.TM.step M c)
      rw [hC]
      exact he
    | running q=>
      obtain ⟨u,hu,hU,hsim⟩:=step_sim M F T c q hs hL hR
      refine ⟨t+u,by omega,?_⟩
      rw [iter_add,he,PNP.TM.steps_succ]
      exact hsim

/-- Ordinary affine clock for the actual combined native machine. -/
theorem actual_physicalClock {n:Nat}(M:PNP.TM.TM n):
    PhysicalClock M (PCMDecisionFull.code (spec M)) 3 0:=by
  intro F k T h hh hT
  obtain ⟨t,ht,hs⟩:=simulate_prefix M F T k (by omega)
  have he:(iter (tick M F) (initial .decision (some (PCMDecisionFull.code (spec M))) T) t).state=
      stopState (PCMDecisionFull.code (spec M)) h:=by
    rw [hs]
    unfold embed
    rw [hh]
    cases h <;> rfl
  rw [iter_same] at he
  have hg:=stop_ge (PCMDecisionFull.code (spec M)) h
  have hge:(PCMDecisionFull.code (spec M)).q≤
    (iterate (tick M F) (initial .decision (some (PCMDecisionFull.code (spec M))) T) t).state:=by
    rw [he];exact hg
  have hlate:=CanonicalTimeNative.terminal_later .decision (PCMDecisionFull.code (spec M)) F
    (initial .decision (some (PCMDecisionFull.code (spec M))) T) t
    (3*(F.length+k+1)+0) (by omega) hge
  exact hlate.trans he

/-- Standard conventional P=NP is now sufficient for genuine native
polynomial-clock total SAT decision, on every raw word. -/
theorem conventional_PeqNP_implies_nativeClocked (h:PeqNP):NativeClockedSAT:=by
  obtain ⟨n,M,hdec,hpoly⟩:=conventional_PeqNP_implies_nativeSAT_inP h
  exact clocked_of_physical M (PCMDecisionFull.code (spec M)) 3 0
    (PCMDecisionFull.code_legal _) (actual_physicalClock M) hdec hpoly

#print axioms iter_same
#print axioms step_left_bound
#print axioms step_right_bound
#print axioms source_stack_bounds
#print axioms initialized_sim
#print axioms simulate_prefix
#print axioms actual_physicalClock
#print axioms conventional_PeqNP_implies_nativeClocked
end
end ATG.PaperII.ReverseActual1069
