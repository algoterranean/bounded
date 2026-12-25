import PaperIIPCMRawFrameAdapter
import PaperIIPCMRawFrameCleanupPath
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMRawFrameAdapterRich
open PaperI.Native Loader FiniteList PCMRawFrameChain PCMRawFrameComplete PCMRawFrameSeedPath PCMRawFrameAdapter
open PCMRawFrameTallyRun (spec lift mapped firstFlag)
open PCMRawFrameTallyWhole (srun_eq crop seeded whole)
open PCMSearchBuffer (srun)
open SourceVirtualInput (Search)
open PCMKernelClosure

def SourceContract (P:Search)(d:Nat):Prop:=
  ∀ w T,(w.length+2)^d≤T→∃ t≤(w.length+2)^d,
       (PCMNormalizeSearch.baseRun P w T t).state=P.q ∧
       (PCMNormalizeSearch.baseRun P w T t).output=mark [PCMDynamicRFull.gate (strip w)]

/-- Strengthened physical verifier endpoint: exposes the original source
configuration rather than forgetting the native work head and cell shape. -/
theorem rich_run (P:Search)(d:Nat)(H:SourceContract P d)
    (r m:Nat)(F a:Word)(T i:Nat)
    (hT:(query r m F a).length+1+((query r m F a).length+2)^d≤T):
    let w:=query r m F a
    Legal .decision (adapter P r m) ∧
    ∃ u≤(w.length+2)^d,∃ t,0<t ∧ t≤frameTime r m F a+1+u ∧
      let z:=shiftConfig (width (seedSegments r m)) (lift P T w 0 (w.length+1+u) (srun P w T u))
      Runs (adapter P r m) F (KeyMove.initialCfg a [] T) t z ∧
      z.state=(if PCMFixedLane.RLane r m (mark F) (mark a) then (adapter P r m).q else (adapter P r m).q+1):=by
  intro w
  change w.length+1+(w.length+2)^d≤T at hT
  let As:=seedSegments r m
  let D:=PCMDecisionFull.code (spec P)
  let f:=PCMRawFrameTally.seedCfg T 0 0 (w.length+1) w
  obtain ⟨v,hv,hs,ho⟩:=H w T (by omega)
  rw [←srun_eq] at hs ho
  obtain ⟨u,hu,he,hpre⟩:=crop P w T v (by rw [hs])
  let z:=lift P T w 0 (w.length+1+u) (srun P w T u)
  have hr:PCMCutoff.iter (step .decision (some D) F) f u=z:=by
    dsimp [f,z,D]
    rw [seeded P w T (w.length+1) (by omega)]
    exact whole P w F T 0 (w.length+1) u (by omega) (by omega) (by omega) hpre
  have hg:PCMDynamicRFull.gate (strip w)=PCMFixedLane.RLane r m (mark F) (mark a):=by
    dsimp [w]
    rw [query_exact]
    simp [strip,unmark_mark,PCMDynamicRFull.gate_exact]
  have hz:z.state=(if PCMFixedLane.RLane r m (mark F) (mark a) then D.q else D.q+1):=by
    change mapped P (srun P w T u).state (firstFlag (srun P w T u).output)=_
    rw [he,hs,ho,hg]
    cases PCMFixedLane.RLane r m (mark F) (mark a)<;>simp [mapped,firstFlag,mark,D,spec,PCMDecisionFull.code]
  have hz':D.q≤z.state:=by rw [hz];split<;>omega
  obtain ⟨j,hj,hju,hjrun⟩:=first_run D F f z u (by change 0<3*P.q;have:=P.pos;omega) hr hz'
  have hP:=seeded_path r m F a T (by dsimp [w] at hT;omega)
  have hi:=inv_replace_state KeyMove.moveCode (link As D) F T i 0 (KeyMove.initialCfg a [] T)
    (inv_mono (KeyMove.initial_inv a [] F T) (Nat.zero_le _)) (Nat.zero_le _)
  obtain ⟨hl,t,ht,htRun⟩:=linked F D (PCMDecisionFull.code_legal _) As _ f _ hP T i hi hjrun
  have htPos:0<t:=by
    by_contra hn
    have ht0:t=0:=by omega
    have hz0:=htRun.1
    rw [ht0] at hz0
    change KeyMove.initialCfg a [] T=shiftConfig (width As) z at hz0
    have he:=congrArg Config.state hz0
    change 0=width As+z.state at he
    have hd:D.q>0:=(PCMDecisionFull.code_legal _).1
    omega
  refine ⟨hl,u,hu.trans hv,t,htPos,by omega,htRun,?_⟩
  rw [adapter,link_q]
  change width As+z.state=_
  rw [hz]
  split<;>rfl

#print axioms rich_run
end ATG.PaperII.PCMRawFrameAdapterRich
