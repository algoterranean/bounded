import PaperIIPCMRawFrameSeedPath
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMRawFrameAdapter
open PaperI.Native Loader FiniteList PCMRawFrameChain PCMRawFrameComplete PCMRawFrameSeedPath
open PCMRawFrameTallyRun (spec)
open SourceVirtualInput (Search)

def adapter (P:Search)(r m:Nat):Code:=link (seedSegments r m) (PCMDecisionFull.code (spec P))

/-- Actual dynamic R acceptance from the retained generated certificate,
with actual unary cleanup tally. Rejection layout is still dirty. -/
theorem adapter_run (P:Search)(d:Nat)
    (H:∀ w T,(w.length+2)^d≤T→∃ t≤(w.length+2)^d,
       (PCMNormalizeSearch.baseRun P w T t).state=P.q ∧
       (PCMNormalizeSearch.baseRun P w T t).output=mark [PCMDynamicRFull.gate (PCMKernelClosure.strip w)])
    (r m:Nat)(F a:Word)(T i:Nat)
    (hT:(query r m F a).length+1+((query r m F a).length+2)^d≤T):
    Legal .decision (adapter P r m) ∧
    ∃ t≤frameTime r m F a+1+((query r m F a).length+2)^d,∃ z,
      Runs (adapter P r m) F (KeyMove.initialCfg a [] T) t z ∧
      z.state=(if PCMFixedLane.RLane r m (mark F) (mark a) then (adapter P r m).q else (adapter P r m).q+1):=by
  let As:=seedSegments r m
  let D:=PCMDecisionFull.code (spec P)
  let w:=query r m F a
  let f:=PCMRawFrameTally.seedCfg T 0 0 (w.length+1) w
  obtain ⟨u,hu,z,hr,hz,_,_⟩:=PCMRawFrameTallyWhole.actual_gate P d H r m F a T hT
  change PCMCutoff.iter (step .decision (some D) F) f u=z at hr
  have hz':D.q≤z.state:=by change (spec P).q≤z.state;rw [hz];split<;> omega
  obtain ⟨j,hj,hju,hjrun⟩:=first_run D F f z u (by change 0<3*P.q;have:=P.pos;omega) hr hz'
  have hP:=seeded_path r m F a T (by omega)
  have hi:=inv_replace_state KeyMove.moveCode (link As D) F T i 0 (KeyMove.initialCfg a [] T)
    (inv_mono (KeyMove.initial_inv a [] F T) (Nat.zero_le _)) (Nat.zero_le _)
  obtain ⟨hl,t,ht,htRun⟩:=linked F D (PCMDecisionFull.code_legal _) As _ f _ hP T i hi hjrun
  refine ⟨hl,t,by omega,shiftConfig (width As) z,htRun,?_⟩
  rw [adapter,link_q]
  change width As+z.state=_
  rw [hz]
  split <;> rfl

#print axioms adapter_run
end ATG.PaperII.PCMRawFrameAdapter
