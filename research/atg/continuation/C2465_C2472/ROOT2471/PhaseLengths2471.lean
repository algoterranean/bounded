import StageBudget2471
import PaidClockContext2470

namespace ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchPhysical2451 ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchRuntime2443 ATG.PaperII.BatchState2465
open ATG.PaperII.PaidClock2470 (ctxState ctxState_length)
open ATG.PaperII.BatchPrefixRuntime (full full_length K)
open PCMEnum (Routine routineAt)
open BatchModel (Raw)
open PNP.Complexity
noncomputable section
set_option maxHeartbeats 1300000

def phaseCap (r:Routine)(m:Nat)(F:Raw)(ij:Pair):Nat:=
  400*(StageSize r m F ij)^3

def firstDone (m:Nat)(F:Raw)(ij:Pair)(ps:List Pair):Raw:=
  ctxState (m+2) (generatorClock ij.1 m) (routineAt ij.1).degree (statePayload m F (ij::ps))

def secondContext (m:Nat)(F:Raw)(ij:Pair)(ps:List Pair):Raw:=
  ConePack.encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)]

/-- A single polynomial cap covers both paid-clock frames at every
trial, and all actual source/intermediate values needed by the
physical per-stage composition. -/
theorem phase_lengths (r:Routine)(m:Nat)(F:Raw)(ij:Pair)(ps:List Pair)
    (hs:Suffix m (ij::ps)):
    (taggedEntry m F (ij::ps)).length≤phaseCap r m F ij ∧
    (statePayload m F (ij::ps)).length≤phaseCap r m F ij ∧
    (∀ t≤generatorClock ij.1 m,
      (ctxState (m+2) t (routineAt ij.1).degree (statePayload m F (ij::ps))).length≤phaseCap r m F ij) ∧
    (∀ t≤generatorClock ij.2 m,
      (ctxState (m+2) t (routineAt ij.2).degree (secondContext m F ij ps)).length≤phaseCap r m F ij):=by
  let N:=StageSize r m F ij
  have hN:2≤N:=by unfold N StageSize;omega
  have hn:N≤N^3:=by simpa using Nat.pow_le_pow_right (by omega : 0<N) (by decide : 1≤3)
  obtain ⟨_,hreach⟩:=suffix_bound hs
  have hreach':ij.1<m ∧ ij.2<m:=hreach ij (by simp)
  have hctx:(statePayload m F (ij::ps)).length≤64*N^3:=by
    have h:=state_payload_cubic m F (ij::ps) hs
    apply h.trans
    unfold N StageSize
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hm:m+2≤N:=by unfold N StageSize;omega
  have hTi:generatorClock ij.1 m≤N:=by unfold N StageSize stageTicks;omega
  have hTj:generatorClock ij.2 m≤N:=by unfold N StageSize stageTicks;omega
  have hdi:(routineAt ij.1).degree≤N:=by
    have h:=routineAt_size2471 ij.1
    unfold Routine.degree
    omega
  have hdj:(routineAt ij.2).degree≤N:=by
    have h:=routineAt_size2471 ij.2
    unfold Routine.degree
    omega
  have hg:(PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)).length≤N:=
    (source_clock ij.1 m).trans hTi
  have hctx2:(secondContext m F ij ps).length≤140*N^3:=by
    unfold secondContext
    rw [ConePack.encode_exact]
    simp
    omega
  change _≤400*N^3 ∧ _≤400*N^3 ∧ _ ∧ _
  refine ⟨?_,by omega,?_,?_⟩
  · unfold taggedEntry
    split
    · rw [List.length_cons,full_length]
      simp [K]
      have hF:F.length≤N:=by unfold N StageSize;omega
      omega
    · simp only [List.length_cons]
      omega
  · intro t ht
    rw [ctxState_length]
    change _≤400*N^3
    omega
  · intro t ht
    rw [ctxState_length]
    change _≤400*N^3
    omega

theorem phaseCap_dom (r:Routine):StageDom r (phaseCap r):=by
  unfold phaseCap
  have h:=stageDom_base r
  have h2:=stageDom_mul r h h
  have h3:=stageDom_mul r h2 h
  simpa [pow_succ,pow_two] using stageDom_mul r (stageDom_const r 400) h3

/-- Both context clock loops can be paid by one bound depending only
on the visited stage's ticks (not the future higher-degree stages). -/
theorem paid_clock_cap_bound (r:Routine)(m:Nat)(F:Raw)(ij:Pair)(ps:List Pair)
    (hs:Suffix m (ij::ps))(p:Polynomial):
    (generatorClock ij.1 m+1)*(p.eval
      (2*(m+2+generatorClock ij.1 m+(routineAt ij.1).degree+
        (statePayload m F (ij::ps)).length)+9)+1)
      ≤(StageSize r m F ij+1)*(p.eval (phaseCap r m F ij)+1) ∧
    (generatorClock ij.2 m+1)*(p.eval
      (2*(m+2+generatorClock ij.2 m+(routineAt ij.2).degree+
        (secondContext m F ij ps).length)+9)+1)
      ≤(StageSize r m F ij+1)*(p.eval (phaseCap r m F ij)+1) :=by
  obtain ⟨_,_,h1,h2⟩:=phase_lengths r m F ij ps hs
  have h1':2*(m+2+generatorClock ij.1 m+(routineAt ij.1).degree+
      (statePayload m F (ij::ps)).length)+9≤phaseCap r m F ij:=by
    have h:=h1 (generatorClock ij.1 m) le_rfl
    rwa [ctxState_length] at h
  have h2':2*(m+2+generatorClock ij.2 m+(routineAt ij.2).degree+
      (secondContext m F ij ps).length)+9≤phaseCap r m F ij:=by
    have h:=h2 (generatorClock ij.2 m) le_rfl
    rwa [ctxState_length] at h
  have ha:generatorClock ij.1 m≤StageSize r m F ij:=by unfold StageSize stageTicks;omega
  have hb:generatorClock ij.2 m≤StageSize r m F ij:=by unfold StageSize stageTicks;omega
  exact ⟨Nat.mul_le_mul (by omega) (Nat.add_le_add_right
    (PNP.Complexity.Polynomial.eval_mono p h1') 1),
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right
    (PNP.Complexity.Polynomial.eval_mono p h2') 1)⟩

#print axioms phase_lengths
#print axioms phaseCap_dom
#print axioms paid_clock_cap_bound
end
end ATG.PaperII.BatchPhysical2471
