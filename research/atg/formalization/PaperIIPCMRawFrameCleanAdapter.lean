import PaperIIPCMRawFrameAdapterRich
set_option maxHeartbeats 650000
namespace ATG.PaperII.PCMRawFrameCleanAdapter
open PaperI.Native Loader Comparator FiniteList
open PCMRawFrameAdapter PCMRawFrameAdapterRich PCMRawFrameComplete
open PCMRawFrameChain PCMRawFrameSeedPath PCMRawFrameCleanupPath
open PCMRawFrameTallyRun (lift)
open PCMSearchBuffer (srun)
open SourceVirtualInput (Search)

def cleanAdapter (P:Search)(r m:Nat):Code:=
  branchCode (adapter P r m) cleaner cleaner.q 0

theorem accept_skip (A B:Code)(F:Word)(T i t:Nat)(c z:Config)
    (ha:Legal .decision A)(hi:Inv .decision (some A) F T i c)
    (ht:0<t)(hr:Runs A F c t z)(hz:z.state=A.q):
    Runs (branchCode A B B.q 0) F c t (shiftConfig B.q z):=by
  have h:=run_branch_prefix A B F c z T i t B.q 0 ha hi ht hr
  refine ⟨?_,?_⟩
  · unfold endAt
    rw [h,getD_map_tr _ _ _ _ _ _ _ (Nat.le_refl _)]
    change branchCfg A.q (A.q+B.q) (A.q+0) (endAt A F c t)=_
    rw [hr.1]
    simp [branchCfg,branchDest,shiftConfig,hz,Nat.add_comm]
  · intro j hj
    rw [h,getD_map_tr _ _ _ _ _ _ _ (by omega),branch_live_id _ _ _ _ (hr.2 j hj)]
    change ((tr A F c t).getD j c).state<A.q+B.q
    exact (hr.2 j hj).trans_le (Nat.le_add_right _ _)

def elapsedBound (r m:Nat)(F a:Word)(d:Nat):Nat:=
  let w:=query r m F a
  let b:=(w.length+2)^d
  frameTime r m F a+1+b+3*(w.length+1+b)+7

/-- Actual native check with complete clean-failure physical contract.
True verdict may skip cleanup. False verdict performs genuine dynamic
tally-driven erasure of all five workspaces, returning to origin. -/
theorem clean_run (P:Search)(d:Nat)(H:SourceContract P d)
    (r m:Nat)(F a:Word)(T i:Nat)
    (hT:(query r m F a).length+2+((query r m F a).length+2)^d≤T):
    Legal .decision (cleanAdapter P r m) ∧
    ∃ t,0<t ∧ t≤elapsedBound r m F a d ∧ ∃ z,
      Runs (cleanAdapter P r m) F (KeyMove.initialCfg a [] T) t z ∧
      (z.state=(if PCMFixedLane.RLane r m (mark F) (mark a) then (cleanAdapter P r m).q else (cleanAdapter P r m).q+1)) ∧
      (PCMFixedLane.RLane r m (mark F) (mark a)=false→
        z=shiftConfig ((cleanAdapter P r m).q+1) (KeyMove.initialCfg [] [] T)):=by
  let A:=adapter P r m
  let B:=cleaner
  let c:=KeyMove.initialCfg a [] T
  let w:=query r m F a
  change w.length+2+(w.length+2)^d≤T at hT
  obtain ⟨ha,u,hu,t,ht,hb,hr,hz⟩:=rich_run P d H r m F a T i (by dsimp [w] at hT;omega)
  let z:=shiftConfig (width (seedSegments r m)) (lift P T w 0 (w.length+1+u) (srun P w T u))
  change Runs A F c t z at hr
  change z.state=(if PCMFixedLane.RLane r m (mark F) (mark a) then A.q else A.q+1) at hz
  have hiA:Inv .decision (some A) F T i c:=
    inv_replace_state KeyMove.moveCode A F T i 0 c (inv_mono (KeyMove.initial_inv a [] F T) (Nat.zero_le _)) (Nat.zero_le _)
  have himid:=run_inv A F c z T i t ha hiA hr
  have hiB:Inv .decision (some B) F T (i+t) {lift P T w 0 (w.length+1+u) (srun P w T u) with state:=0}:=by
    have h:=inv_replace_state A B F T (i+t) 0 z himid (Nat.zero_le _)
    exact h
  obtain ⟨hB,v,hv,hvRun⟩:=cleaner_from_lift P w F T u (i+t) (by dsimp [w] at *;omega) hiB
  have hC:Legal .decision (cleanAdapter P r m):=branch_legal_wide A B B.q 0 ha hB (by omega) (Nat.zero_le _)
  refine ⟨hC,?_⟩
  by_cases hgate:PCMFixedLane.RLane r m (mark F) (mark a)=true
  · have hA:z.state=A.q:=by rw [hz,if_pos hgate]
    refine ⟨t,ht,?_,shiftConfig B.q z,accept_skip A B F T i t c z ha hiA ht hr hA,?_,?_⟩
    · change t≤frameTime r m F a+1+(w.length+2)^d+3*(w.length+1+(w.length+2)^d)+7
      change u≤(w.length+2)^d at hu
      omega
    · rw [if_pos hgate]
      change B.q+z.state=A.q+B.q
      omega
    · intro hfalse;rw [hgate] at hfalse;contradiction
  · have hA:z.state=A.q+1:=by rw [hz,if_neg hgate]
    let vLast:=shiftConfig (B.q+1) (KeyMove.initialCfg [] [] T)
    have hvr:Runs B F {z with state:=0} v vLast:=hvRun
    have hjoin:=run_branch_then A B F c z vLast T i t v B.q 0 0 ha hB hiA ht hr
      (Or.inr ⟨hA,rfl⟩) hvr hiB
    refine ⟨t+v,by omega,?_,shiftConfig A.q vLast,hjoin,?_,?_⟩
    · change t+v≤frameTime r m F a+1+(w.length+2)^d+3*(w.length+1+(w.length+2)^d)+7
      change u≤(w.length+2)^d at hu
      change v≤3*(w.length+1+u)+7 at hv
      omega
    · rw [if_neg hgate]
      change A.q+(B.q+1)=A.q+B.q+1
      omega
    · intro _
      rw [DynamicStages.shift_twice]
      change shiftConfig (A.q+(B.q+1)) (KeyMove.initialCfg [] [] T)=shiftConfig (A.q+B.q+1) (KeyMove.initialCfg [] [] T)
      rw [Nat.add_assoc]

#print axioms clean_run
end ATG.PaperII.PCMRawFrameCleanAdapter
