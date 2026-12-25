import PaperIISourceRecursionCyclicRows
import PaperIIPCMParamPrefix
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.SourceRecursionCyclic
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset)
open PCMSearchPhase (RuleAt)
open PCMCompositionPhases (silentCounter)
open PCMCutoff (iter iter_add)
open SourceRecursionPhysical (Ready handoff)
open PCMKernelClosure (pairRaw)

theorem ready_good (M:Bool) (A:List Nat) (b L ext:Nat) (F:Word) (h:Ready M A b L ext F):Good A :=
  (h 0 (by decide)).good

theorem ready_ext (M:Bool) (A:List Nat) (b L ext ext':Nat) (F:Word):
    Ready M A b L ext F ↔ Ready M A b L ext' F := by
  cases M <;> rfl

theorem decision_end_good (Q:PCMDecisionCounter.Spec) (G:Word) (T h k n y m:Nat)
    (A C:List Nat) (gA:Good A)
    (hr:iter (step .decision (some (PCMDecisionCounter.code Q)) G) (PCMDecisionCounter.cfg T 0 h k A) n=
      PCMDecisionCounter.cfg T Q.q y m C): Good C := by
  obtain ⟨v,x,k',C',he,hg⟩:=PCMCompositionPhases.counterShape Q G T 0 h k n A gA
  change iter (step .decision (some (PCMDecisionCounter.code Q)) G) (PCMDecisionCounter.cfg T 0 h k A) n=
      PCMDecisionCounter.cfg T v x k' C' at he
  rw [hr] at he
  have h:=congrArg (fun c:Config=>c.workCells.getD 0 []) he
  change C=C' at h
  rwa [h]

def budget (t L:Nat):Nat := (t+1)*(40*L+152)+20*L+58

/-- One actual iteration including literal unary control, actual linked
source body, genuine alternate-input reset and committed input move. -/
theorem one_iteration (P:Search) (pre p0 p1:List Phase) (M:Bool) (F G Y:Word)
    (L ext T b t l:Nat) (A B:List Nat) (out:Word)
    (hL:F.length+1≤L) (he:ext≤G.length) (ht:t<L)
    (hs:(PCMSearchBuffer.srun P F L t).state=P.q)
    (hy:(PCMSearchBuffer.srun P F L t).output=Y)
    (ha:inputSymbol G ext=2) (hR:Ready M A b L ext F) (gB:Good B):
    ∃ u C,u≤budget t L ∧
      iter (step .search (some (code (machine P pre p0 p1))) G)
        (cfg T (forkAt P pre M) ext b l A B out) u=
      cfg T (forkAt P pre (!M)) (ext+1) b l C B out ∧
      Ready (!M) C b L (ext+1) Y := by
  have gA:=ready_good _ _ _ _ _ _ hR
  obtain ⟨n,A',C,hn,hr,hreset,hNext⟩:=handoff P M F G Y L ext T b t A hL (by omega) ht hs hy hR
  let Q:=PCMSourceSimulator.spec (SourceRecursionShift.spec P M)
  let R:=SourceRecursionReset.resetSpec M
  have hQ:RuleAt (machine P pre p0 p1) (silentCounter Q) false (bodyAt P pre M):=body_rule P pre p0 p1 M
  have hRr:RuleAt (machine P pre p0 p1) (silentCounter R) false (resetAt P pre M):=reset_rule P pre p0 p1 M
  have gA':Good A':=decision_end_good Q G _ _ _ _ _ _ _ _ gA hr
  have gC:Good C:=ready_good _ _ _ _ _ _ hNext
  obtain ⟨u,hu,huRun⟩:=counter_transfer Q _ _ hQ G T ext b l n ext b A B A' out gA gB hr
  obtain ⟨v,hv,hvRun⟩:=counter_transfer R _ _ hRr G T ext b l (20*L+56) ext b A' B C out gA' gB hreset
  have hFork:=fork_step P pre p0 p1 M G T ext b l A B out (by omega) gA gB
  rw [ha,if_pos rfl] at hFork
  have hJump:=jump_step P pre p0 p1 M G T ext b l C B out he gC gB
  change iter _ _ u=cfg T (resetAt P pre M) ext b l A' B out at huRun
  change iter _ _ v=cfg T (jumpAt P pre M) ext b l C B out at hvRun
  refine ⟨1+u+v+1,C,by unfold budget;omega,?_,(ready_ext _ _ _ _ _ _ _).mp hNext⟩
  rw [iter_add,iter_add,iter_add]
  change iter _ (iter _ (iter _ (step _ _ _ _) u) v) 1=_
  simp only [iter]
  rw [hFork,huRun,hvRun]
  exact hJump

def role (M:Bool):Nat→Bool
  | 0=>M
  | n+1=>!(role M n)

/-- Genuine repetition with a single fixed finite table. The hypothesis
describes a total source body on each actual visited input, not a
supplied row label; the conclusion is actual native execution of the
same table, bounded by n times the one-iteration ordinary polynomial
budget. There is no code expansion in n. -/
theorem iterate_body (P:Search) (pre p0 p1:List Phase) (M:Bool)
    (G:Word) (F:Nat→Word) (times:Nat→Nat) (L ext T b l K n:Nat)
    (A B:List Nat) (out:Word) (gB:Good B)
    (hR:Ready M A b L ext (F 0))
    (hL:∀ i<n,(F i).length+1≤L)
    (ht:∀ i<n,times i<L ∧ times i≤K)
    (hs:∀ i<n,(PCMSearchBuffer.srun P (F i) L (times i)).state=P.q)
    (hy:∀ i<n,(PCMSearchBuffer.srun P (F i) L (times i)).output=F (i+1))
    (hExt:∀ i<n,ext+i≤G.length ∧ inputSymbol G (ext+i)=2):
    ∃ u C,u≤n*budget K L ∧
      iter (step .search (some (code (machine P pre p0 p1))) G)
        (cfg T (forkAt P pre M) ext b l A B out) u=
      cfg T (forkAt P pre (role M n)) (ext+n) b l C B out ∧
      Ready (role M n) C b L (ext+n) (F n) := by
  induction n with
  | zero=>exact ⟨0,A,by simp,rfl,hR⟩
  | succ n ih=>
    obtain ⟨u,C,hu,hr,hReady⟩:=ih
      (fun i hi=>hL i (by omega)) (fun i hi=>ht i (by omega))
      (fun i hi=>hs i (by omega)) (fun i hi=>hy i (by omega)) (fun i hi=>hExt i (by omega))
    have hn:n<n+1:=by omega
    obtain ⟨v,D,hv,hStep,hNext⟩:=one_iteration P pre p0 p1 (role M n) (F n) G (F (n+1))
      L (ext+n) T b (times n) l C B out (hL n hn) (hExt n hn).1 (ht n hn).1
      (hs n hn) (hy n hn) (hExt n hn).2 hReady gB
    have hb:budget (times n) L≤budget K L:=by
      unfold budget
      have h:=Nat.mul_le_mul_right (40*L+152) (show times n+1≤K+1 by have:=(ht n hn).2;omega)
      omega
    refine ⟨u+v,D,?_,?_,?_⟩
    · rw [Nat.succ_mul];omega
    · rw [iter_add,hr,hStep]
      rfl
    · exact hNext

/-- Concrete marked pair with unary N as first component has precisely
N true header symbols and then an actual false delimiter. -/
theorem header_true (N i:Nat) (params:Word) (hi:i<N):
    i+1≤(pairRaw (List.replicate N true) params).length ∧
    inputSymbol (pairRaw (List.replicate N true) params) (i+1)=2 := by
  rw [PCMParamPrefix.pair_raw]
  have hlen:i+1≤(PCMParamPrefix.leftPrefix (List.replicate N true)++params).length:=by
    simp [PCMParamPrefix.leftPrefix];omega
  refine ⟨hlen,?_⟩
  have hval:(PCMParamPrefix.leftPrefix (List.replicate N true)++params).getD i false=true:=by
    simp only [PCMParamPrefix.leftPrefix,List.length_replicate]
    rw [List.getD_append _ _ _ _ (by simp;omega),List.getD_append _ _ _ _ (by simp;omega),
      List.getD_append _ _ _ _ (by simp;omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,hi]
  unfold inputSymbol
  rw [if_neg (by omega),if_pos hlen,show i+1-1=i by omega,hval]
  decide

theorem header_false (N:Nat) (params:Word):
    inputSymbol (pairRaw (List.replicate N true) params) (N+1)=1 := by
  rw [PCMParamPrefix.pair_raw]
  simpa [PCMParamPrefix.leftPrefix,List.append_assoc] using
    PCMParamPrefix.symbol_prefix (List.replicate N true) (List.replicate N true++params) false

end ATG.PaperII.SourceRecursionCyclic
#print axioms ATG.PaperII.SourceRecursionCyclic.ready_good
#print axioms ATG.PaperII.SourceRecursionCyclic.ready_ext
#print axioms ATG.PaperII.SourceRecursionCyclic.decision_end_good
#print axioms ATG.PaperII.SourceRecursionCyclic.one_iteration
#print axioms ATG.PaperII.SourceRecursionCyclic.iterate_body
#print axioms ATG.PaperII.SourceRecursionCyclic.header_true
#print axioms ATG.PaperII.SourceRecursionCyclic.header_false
