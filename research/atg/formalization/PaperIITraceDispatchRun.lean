import PaperIITraceDispatch
/-! Genuine physical timer forks and source simulator commits in the
new row-dispatch machine. No fake clock tick or appended output occurs. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceDispatchRun
open PaperI.Native PCMSearchTwin TraceDispatch
open PCMSearchPhase (cfg2 embed)
open PCMClockSplice (Good read_good tape_good)
open PCMRight (tape tape_read set_same)
open PCMSourceSimulator (readBase rowBase sourceRow)
open PCMPreCommit (isCommit)
open PCMCutoff (iter iter_add)

theorem fork_action (p:Plan) (i a w v:Nat) (hi:i<p.P.q+2):
    (spec p).action (start p i+p.W) a w v=
      if p.M then embed true 0 (fork p i v w) else fork p i w v := by
  have h:=start_strict p hi
  change start p i+p.W+1≤sim p at h
  have h0:¬start p i+p.W<p.init.q:=by unfold start;omega
  have h1:start p i+p.W<sim p:=by omega
  have he:start p i+p.W-p.init.q=p.W+i*(p.W+1):=by unfold start;omega
  have hdiv:(p.W+i*(p.W+1))/(p.W+1)=i:=by
    rw [Nat.mul_comm i (p.W+1),Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have hmod:(p.W+i*(p.W+1))%(p.W+1)=p.W:=by
    rw [Nat.mul_comm i (p.W+1),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  simp [spec,action,h0,h1,he,hdiv,hmod]

theorem fork_step (p:Plan) (X:Word) (T i h l:Nat) (A B:List Nat) (out:Word)
    (hi:i<p.P.q+2) (hA:Good A) (hB:Good B):
    let r:=fork p i (A.getD 0 0) (B.getD l 0)
    step .search (some (code (spec p))) X (cfg2 p.M T (start p i+p.W) h 0 l A B out)=
      cfg2 p.M T r.dest (moveInput X.length h r.inputMove) (moveHead 0 r.workMove) (moveHead l r.workMove2)
        (A.set 0 r.write) (B.set l r.write2) (out++appendAction .search r.out) := by
  intro r
  have h:=start_strict p hi
  change start p i+p.W+1≤sim p at h
  have hs:start p i+p.W<(spec p).q:=by change start p i+p.W<Q p;unfold Q;omega
  cases hm:p.M
  · simp only [cfg2,hm,Bool.false_eq_true,if_false]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ hA) (read_good _ _ hB),fork_action _ _ _ _ _ hi]
    simp [hm,r]
  · simp only [cfg2,hm,if_true]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ hB) (read_good _ _ hA),fork_action _ _ _ _ _ hi]
    simp [hm,embed,r]

theorem fork_tick (p:Plan) (X:Word) (T L j i h:Nat) (A:List Nat) (out:Word)
    (hi:i<p.P.q+2) (hA:Good A) (hh:h≤X.length+1) (hj:j≤L) (hT:L<T):
    step .search (some (code (spec p))) X (cfg2 p.M T (start p i+p.W) h 0 (j+1) A (tape T L) out)=
      if j=L then cfg2 p.M T (Q p) h 0 (j+1) A (tape T L) out
      else if i<p.P.q then cfg2 p.M T (sim p+readBase i) h 0 (j+1) A (tape T L) out
      else cfg2 p.M T (start p i) h 0 (j+2) A (tape T L) out := by
  rw [fork_step p X T i h (j+1) A (tape T L) out hi hA (tape_good _ _)]
  have hv:(tape T L).getD (j+1) 0=if j=L then 0 else 1:=by
    rw [tape_read _ _ _ (by omega)]
    by_cases he:j=L <;> simp [he,show j+1≤L ↔ j≠L by omega]
  have hAs:=set_same A 0
  have hBs:=set_same (tape T L) (j+1)
  by_cases he:j=L
  · have hz:(tape T L).getD (j+1) 0=0:=hv.trans (if_pos he)
    rw [hz] at hBs
    simp only [fork,hz,if_true,if_pos he]
    simp only [moveInput,moveHead,Nat.min_eq_right hh,appendAction, hAs,hBs, Nat.add_sub_cancel, Nat.zero_add, List.append_nil]
    simp
  · have hz:(tape T L).getD (j+1) 0=1:=hv.trans (if_neg he)
    have hn:(tape T L).getD (j+1) 0≠0:=by omega
    simp only [fork,if_neg hn,if_neg he]
    by_cases hl:i<p.P.q
    · simp only [if_pos hl]
      simp only [hBs,hAs]
      simp [moveInput,moveHead,Nat.min_eq_right hh,appendAction]
    · simp only [if_neg hl,Nat.min_eq_left (show i≤p.P.q+1 by omega)]
      simp only [hBs,hAs]
      simp [moveInput,moveHead,Nat.min_eq_right hh,appendAction]

theorem sim_action (p:Plan) (s a w v:Nat):
    (spec p).action (sim p+s) a w v=
      if p.M then embed true 0 (simulate p s a v w) else simulate p s a w v := by
  have hh:=start_mono p (show 0≤p.P.q+2 by omega)
  change start p 0≤sim p at hh
  simp [start] at hh
  have h0:¬sim p+s<p.init.q:=by omega
  have h1:¬sim p+s<sim p:=by omega
  simp [spec,action,h0,h1]

theorem sim_step (p:Plan) (X:Word) (T s h k l:Nat) (A B:List Nat) (out:Word)
    (hs:s<(PCMPreCommit.spec p.P).q) (hA:Good A) (hB:Good B):
    let r:=simulate p s (inputSymbol X h) (A.getD k 0) (B.getD l 0)
    step .search (some (code (spec p))) X (cfg2 p.M T (sim p+s) h k l A B out)=
      cfg2 p.M T r.dest (moveInput X.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out) := by
  intro r
  have hs':sim p+s<(spec p).q:=by change sim p+s<Q p;unfold Q;omega
  cases hm:p.M
  · simp only [cfg2,hm,Bool.false_eq_true,if_false]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs' (read_good _ _ hA) (read_good _ _ hB),sim_action]
    simp [hm,r]
  · simp only [cfg2,hm,if_true]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs' (read_good _ _ hB) (read_good _ _ hA),sim_action]
    simp [hm,embed,r]

theorem pre_step (p:Plan) (X:Word) (T s h k l:Nat) (A B:List Nat) (out:Word)
    (hs:s<(PCMPreCommit.spec p.P).q) (hc:isCommit p.P s=false) (hA:Good A) (hB:Good B):
    step .search (some (code (spec p))) X (cfg2 p.M T (sim p+s) h k l A B out)=
      PCMSearchPhase.lift p.M (sim p) T (PCMCompositionPhases.liftCounter T l B out
        (step .decision (some (PCMDecisionCounter.code (PCMPreCommit.spec p.P))) X (PCMDecisionCounter.cfg T s h k A))) := by
  rw [sim_step _ _ _ _ _ _ _ _ _ _ hs hA hB,
    PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs (read_good _ _ hA)]
  simp [simulate,hc,PCMNativePhaseList.shift,PCMCompositionPhases.silentCounter,
    PCMCompositionPhases.liftCounter_cfg,PCMSearchPhase.lift_cfg,appendAction,moveHead,set_same]

theorem pre_run (p:Plan) (X:Word) (T s h l:Nat) (A B:List Nat) (out:Word)
    (hA:Good A) (hB:Good B) (hh:h≤X.length+1) (n:Nat)
    (safe:∀ j<n,isCommit p.P (PCMPreCommit.run p.P X T s h 0 A j).state=false ∧
        (PCMPreCommit.run p.P X T s h 0 A j).state<(PCMPreCommit.spec p.P).q):
    iter (step .search (some (code (spec p))) X) (cfg2 p.M T (sim p+s) h 0 l A B out) n=
      PCMSearchPhase.lift p.M (sim p) T (PCMCompositionPhases.liftCounter T l B out
        (PCMPreCommit.run p.P X T s h 0 A n)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iter,ih (fun j hj=>safe j (by omega))]
    obtain ⟨v,x,k,C,hr,hx,gC⟩:=PCMPreCommit.shape p.P X T s h 0 A n hh hA
    obtain ⟨hc,hs⟩:=safe n (by omega)
    rw [hr] at hc hs
    change isCommit p.P v=false at hc
    change v<(PCMPreCommit.spec p.P).q at hs
    change step .search (some (code (spec p))) X (PCMSearchPhase.lift p.M (sim p) T
      (PCMCompositionPhases.liftCounter T l B out (PCMPreCommit.run p.P X T s h 0 A n)))=
      PCMSearchPhase.lift p.M (sim p) T (PCMCompositionPhases.liftCounter T l B out
        (step .decision (some (PCMDecisionCounter.code (PCMPreCommit.spec p.P))) X (PCMPreCommit.run p.P X T s h 0 A n)))
    rw [hr,PCMCompositionPhases.liftCounter_cfg,PCMSearchPhase.lift_cfg]
    exact pre_step _ _ _ _ _ _ _ _ _ _ hs hc gC hB

theorem commit_tick (p:Plan) (X:Word) (T L j r h:Nat) (A:List Nat) (out:Word)
    (hr:r<972*p.P.q) (hj:j<L) (hT:L<T) (hA:Good A):
    step .search (some (code (spec p))) X
      (cfg2 p.M T (sim p+(rowBase p.P r+130)) h 0 (j+1) A (tape T L) out)=
      cfg2 p.M T (start p (sourceRow p.P r).dest) (moveInput X.length h (sourceRow p.P r).inputMove)
        0 (j+2) A (tape T L) out := by
  have hs:rowBase p.P r+130<(PCMPreCommit.spec p.P).q:=by
    change rowBase p.P r+130<PCMSourceSimulator.q p.P
    unfold PCMSourceSimulator.q rowBase PCMSourceSimulator.rowWidth
    omega
  rw [sim_step _ _ _ _ _ _ _ _ _ _ hs hA (tape_good _ _)]
  obtain ⟨h1,h2,h3⟩:=PCMSourceSimulator.row_decode_base p.P r 130 hr (by decide)
  have hd:=(PCMSourceSimulator.sourceRow_legal p.P r hr).1
  simp [simulate,PCMPreCommit.at_commit,h2,Nat.min_eq_left hd,moveHead,appendAction,set_same]

#print axioms fork_action
#print axioms fork_step
#print axioms fork_tick
#print axioms sim_action
#print axioms sim_step
#print axioms pre_step
#print axioms pre_run
#print axioms commit_tick
end ATG.PaperII.TraceDispatchRun
