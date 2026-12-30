import PaidTaggedFrames
import ActualPaidClock2471
import StageBudget2471

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchPhysical2451 (statePayload guardStage Pair schedule)
open ATG.PaperII.BatchPhysical2459 (Suffix)
open ATG.PaperII.PaidClock2470
open ATG.PaperII.BatchState2465 (state_payload_cubic suffix_bound)
open PCMKernelClosure PCMEnum
open BatchRuntime2443 (sourceSeed generatorClock stageTicks)
open PaperI.Native PNP.TM PNP.Complexity PNP.Strings ConePack
set_option maxHeartbeats 500000

def phase0 (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) : Word :=
  ctxState (m+2) 0 (routineAt ij.1).degree (statePayload m F (ij::ps))
def phase1 (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) : Word :=
  ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree (statePayload m F (ij::ps))
def phase2 (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) : Word :=
  ctxState (m+2) 0 (routineAt ij.2).degree
    (encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)])

def clockTime (p : Polynomial) (b d : Nat) (x : Word) : Nat :=
  (b^d+1)*(p.eval (2*(b+b^d+d+x.length)+9)+1)

def liveBudget (p q h s : Polynomial) (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) : Nat :=
  p.eval (taggedEntry m F (ij::ps)).length +
  clockTime q (m+2) (routineAt ij.1).degree (statePayload m F (ij::ps)) +
  h.eval (phase1 m F ij ps).length +
  clockTime q (m+2) (routineAt ij.2).degree
    (encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)]) +
  s.eval (secondDone m F ij ps).length

def badBudget (p q h s : Polynomial) (m : Nat) (F : Word) : Nat :=
  p.eval (taggedEntry m F (schedule m)).length +
  clockTime q 1 0 [] + h.eval dummyDone.length + clockTime q 1 0 [] + s.eval dummyDone.length

theorem clock_clean {n : Nat} (M : TM n) (p : Polynomial)
    (h : ∀ b d : Nat,∀ x:Word,1≤b→∃ u,u≤clockTime p b d x ∧
      let c:=steps M (initConfig M (ctxState b 0 d x)) u
      c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (initTape (ctxState b (b^d) d x)))
    (b d : Nat) (x : Word) (hb : 1≤b) :
    CleanOutputsWithin M (ctxState b 0 d x) (ctxState b (b^d) d x) (clockTime p b d x) := by
  obtain ⟨u,hu,hr⟩:=h b d x hb
  dsimp only at hr
  let c:=steps M (initConfig M (ctxState b 0 d x)) u
  refine ⟨u,hu,c.tape,?_,hr.2⟩
  exact config_state_eq c _ hr.1

theorem actual_phases (r : Routine) (f : Word→Word) (hf : WRep f) (he : PaidRunner f) :
    ∃ n,∃ M : TM n,∃ p q h s : Polynomial,
      (∀ m F ij ps,(RawParser.parse (mark F)).isSome=true →
        CleanOutputsWithin M (taggedEntry m F (ij::ps)) (taggedResult r m F ij ps)
          (liveBudget p q h s m F ij ps)) ∧
      (∀ m F,(RawParser.parse (mark F)).isSome=false →
        CleanOutputsWithin M (taggedEntry m F (schedule m)) (taggedAnswer false)
          (badBudget p q h s m F)) := by
  obtain ⟨g,hg,hge⟩:=actual_paid_post r f hf he
  obtain ⟨n0,A,p,hA⟩:=ATG.PaperII.SearchShadow2463.nativeClean2471 prepTagged prepTagged_rep
  obtain ⟨nc,C,q,hC⟩:=actual_context_clock
  obtain ⟨n1,D,h,hD⟩:=ATG.PaperII.SearchShadow2463.nativeClean2471 (midTagged f) (midTagged_rep f hf)
  obtain ⟨n2,E,s,hE⟩:=ATG.PaperII.SearchShadow2463.nativeClean2471 (endTagged g) (endTagged_rep g hg)
  refine ⟨_,seq (seq (seq (seq A C) D) C) E,p,q,h,s,?_⟩
  constructor
  · intro m F ij ps hlegal
    let x:=statePayload m F (ij::ps)
    let y:=encode [x,PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)]
    have hrA:=hA (taggedEntry m F (ij::ps))
    rw [prepTagged_live _ _ _ _ hlegal] at hrA
    have hrC0:=clock_clean C q hC (m+2) (routineAt ij.1).degree x (by omega)
    have hrD:=hD (phase1 m F ij ps)
    unfold phase1 at hrD
    rw [midTagged_live f he] at hrD
    have hrC1:=clock_clean C q hC (m+2) (routineAt ij.2).degree y (by omega)
    have hrE:=hE (secondDone m F ij ps)
    rw [endTagged_live r g hge] at hrE
    have h0:=hrA.seq hrC0
    have h1:=h0.seq hrD
    have h2:=h1.seq hrC1
    have h3:=h2.seq hrE
    exact h3
  · intro m F hbad
    have h0:=hA (taggedEntry m F (schedule m))
    rw [prepTagged_bad _ _ _ hbad] at h0
    have hC':CleanOutputsWithin C dummyStart dummyDone (clockTime q 1 0 []) :=
      clock_clean C q hC 1 0 [] (by decide)
    have h1:=hD dummyDone
    rw [midTagged_dummy] at h1
    have h2:=hE dummyDone
    rw [endTagged_dummy] at h2
    exact (((h0.seq hC').seq h1).seq hC').seq h2

#print axioms clock_clean
#print axioms actual_phases
end ATG.PaperII.BatchDynamic2468
