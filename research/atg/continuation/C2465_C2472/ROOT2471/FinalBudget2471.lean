import ActualPhases
import PhaseLengths2471
import BodyOnly2463

namespace ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchPhysical2451 ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchRuntime2443 ATG.PaperII.BatchState2465
open ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchPrefixRuntime (full full_length K)
open ATG.PaperII.PaidClock2470
open PCMEnum (Routine routineAt)
open BatchModel (Raw)
open PNP.Complexity PNP.TM
noncomputable section
set_option maxHeartbeats 2000000

def commonLive (r:Routine)(p q h s:Polynomial)(m:Nat)(F:Raw)(ij:Pair):Nat:=
  p.eval (phaseCap r m F ij) +
  (StageSize r m F ij+1)*(q.eval (phaseCap r m F ij)+1) +
  h.eval (phaseCap r m F ij) +
  (StageSize r m F ij+1)*(q.eval (phaseCap r m F ij)+1) +
  s.eval (phaseCap r m F ij)

theorem live_le_common (r:Routine)(p q h s:Polynomial)(m:Nat)(F:Raw)(ij:Pair)(ps:List Pair)
    (hs:Suffix m (ij::ps)):
    liveBudget p q h s m F ij ps≤commonLive r p q h s m F ij:=by
  obtain ⟨he,_,h0,h1⟩:=phase_lengths r m F ij ps hs
  obtain ⟨hc0,hc1⟩:=paid_clock_cap_bound r m F ij ps hs q
  have hh: (BatchDynamic2468.phase1 m F ij ps).length≤phaseCap r m F ij:=by
    simpa [BatchDynamic2468.phase1,generatorClock] using h0 (generatorClock ij.1 m) le_rfl
  have hh': (secondDone m F ij ps).length≤phaseCap r m F ij:=by
    simpa [secondDone,generatorClock,secondContext] using h1 (generatorClock ij.2 m) le_rfl
  have hp:=Polynomial.eval_mono p he
  have hh0:=Polynomial.eval_mono h hh
  have hh1:=Polynomial.eval_mono s hh'
  unfold liveBudget commonLive clockTime
  unfold generatorClock at hc0 hc1
  unfold secondContext at hc1
  omega

theorem commonLive_dom (r:Routine)(p q h s:Polynomial):StageDom r (commonLive r p q h s):=by
  have hp:=stageDom_eval r (phaseCap_dom r) p
  have hq:=stageDom_eval r (phaseCap_dom r) q
  have hh:=stageDom_eval r (phaseCap_dom r) h
  have hs:=stageDom_eval r (phaseCap_dom r) s
  have hc:=stageDom_mul r (stageDom_add r (stageDom_base r) (stageDom_const r 1))
    (stageDom_add r hq (stageDom_const r 1))
  exact stageDom_add r (stageDom_add r (stageDom_add r (stageDom_add r hp hc) hh) hc) hs

theorem live_budget_bound (r:Routine)(p q h s:Polynomial):
    ∃ C e,∀ m F ij ps,Suffix m (ij::ps) →
       liveBudget p q h s m F ij ps≤stageBudget r C e m F ij:=by
  obtain ⟨C,e,hb⟩:=stageDom_actual_budget r _ (commonLive_dom r p q h s)
  refine ⟨C,e,?_⟩
  intro m F ij ps hs
  obtain ⟨_,hr⟩:=suffix_bound hs
  obtain ⟨hi,hj⟩:=hr ij (by simp)
  exact (live_le_common r p q h s m F ij ps hs).trans (hb m F ij hi hj)

theorem bad_budget_bound (p q h s:Polynomial):
    ∃ C d:Nat,∀ m F,badBudget p q h s m F≤C*(m+F.length+2)^d+C:=by
  let k:=clockTime q 1 0 []+h.eval dummyDone.length+clockTime q 1 0 []+s.eval dummyDone.length
  refine ⟨ATG.PaperII.ReverseClock1069.mass p+k,2*p.length,?_⟩
  intro m F
  let N:=m+F.length+2
  have hN:2≤N:=by dsimp [N];omega
  have hlen:(taggedEntry m F (schedule m)).length=N:=by
    rw [taggedEntry,if_pos rfl,List.length_cons,full_length]
    simp [K,N]; omega
  have hp:=ATG.PaperII.ReverseClock1069.eval_bound p N
  have hh:(N+2)^p.length≤N^(2*p.length):=by
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_two]
    have h:=Nat.mul_le_mul_left N hN
    omega
  have hp':p.eval N≤ATG.PaperII.ReverseClock1069.mass p*N^(2*p.length):=
    hp.trans (Nat.mul_le_mul_left _ hh)
  unfold badBudget
  rw [hlen]
  change p.eval N+clockTime q 1 0 []+h.eval dummyDone.length+clockTime q 1 0 []+s.eval dummyDone.length≤_
  have hM:=Nat.mul_le_mul_right (N^(2*p.length)) (Nat.le_add_right (ATG.PaperII.ReverseClock1069.mass p) k)
  change _≤(ATG.PaperII.ReverseClock1069.mass p+k)*N^(2*p.length)+(ATG.PaperII.ReverseClock1069.mass p+k)
  dsimp only [k] at hM ⊢
  omega

theorem actual_body_closed (r:Routine):
    ∃ n,∃ body:TM n,∃ C e C' e',
      BodyEquiv body r (stageBudget r C e) ∧ MalformedEquiv body C' e':=by
  obtain ⟨n,M,p,q,h,s,hl,hb⟩:=actual_phases_closed r
  obtain ⟨C,e,hC⟩:=live_budget_bound r p q h s
  obtain ⟨C',e',hC'⟩:=bad_budget_bound p q h s
  have hcore:TaggedCore M r C e:=by
    intro m F ij ps hs hf
    obtain ⟨u,hu,tape,ht,he⟩:=hl m F ij ps hf
    exact ⟨u,hu.trans (hC m F ij ps hs),tape,ht,he⟩
  have hmal:TaggedMalformed M C' e':=by
    intro m F hf
    obtain ⟨u,hu,tape,ht,he⟩:=hb m F hf
    exact ⟨u,hu.trans (hC' m F),tape,ht,he⟩
  exact ⟨_,actualBody M,C+4,e,C'+4,e',tagged_body_equiv M r C e hcore,
    tagged_malformed_equiv M C' e' hmal⟩

#print axioms live_budget_bound
#print axioms bad_budget_bound
#print axioms actual_body_closed
end
end ATG.PaperII.BatchPhysical2471
