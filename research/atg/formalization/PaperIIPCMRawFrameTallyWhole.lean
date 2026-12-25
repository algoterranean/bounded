import PaperIIPCMRawFrameTallyRun
import PaperIIPCMRawFrameComplete
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMRawFrameTallyWhole
open PaperI.Native PCMRawFrameTallyRun
open PCMSearchBuffer (srun exact_buffer)
open PCMRawFrameTally (seedCfg tally)
open SourceVirtualInput (Search)
open PCMCutoff (iter iter_add)
open PCMClockSplice (Good zeroTape)
open PCMRawFrameComplete (query)
open PCMDecisionFull (code)
open PCMKernelClosure

theorem whole (P:Search)(F G:Word)(T ext n t:Nat)
    (he:ext≤G.length+1)(hT:F.length+1≤T)(hn:n+t≤T)
    (hl:∀ j<t,(srun P F T j).state<P.q):
    iter (step .decision (some (code (spec P))) G)
      (lift P T F ext n (initial .search (some (PCMSearchTwin.code P)) T)) t=
      lift P T F ext (n+t) (srun P F T t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    obtain ⟨s,h,k,l,A,B,out,hs,hbuf,hout,ha,hb⟩:=exact_buffer P F T t (by omega)
    have hh: (srun P F T t).inputHead≤F.length+1:=(SourceVirtualWhole.source_inv P F T t).2.1
    rw [hs] at hh
    have hh':h≤F.length+1:=hh
    have hs':s<P.q:=by have hx:=hl t (by omega);rw [hs] at hx;exact hx
    rw [iter,ih (by omega) (fun j hj=>hl j (by omega)),hs]
    change step .decision (some (code (spec P))) G (lift P T F ext (n+t) (PCMSearchTwin.cfg T s h k l A B out))=
      lift P T F ext (n+t+1) (step .search (some (PCMSearchTwin.code P)) F (srun P F T t))
    rw [hs]
    exact tick P F G T ext (n+t) s h k l A B out hs' he hh' hT (by omega) ha hb

theorem seeded (P:Search)(F:Word)(T n:Nat)(hT:F.length≤T):
    seedCfg T 0 0 n F=lift P T F 0 n (initial .search (some (PCMSearchTwin.code P)) T):=by
  rw [PCMSearchTwin.initial_cfg,lift_cfg]
  simp [seedCfg,mapped,firstFlag,P.pos,PCMRawFrameLiteral.dataTape_eq_inputTape F T hT,
    PCMRawFrameOrigins.marker_eq,zeroTape]

theorem srun_eq (P:Search)(F:Word)(T t:Nat):srun P F T t=PCMNormalizeSearch.baseRun P F T t:=by
  rw [PCMTotalSerial.base_eq,←SourceSerialPhase.iter_eq];rfl

theorem frozen (P:Search)(F:Word)(T j u:Nat)(hj:P.q≤(srun P F T j).state):
    srun P F T (j+u)=srun P F T j:=by
  rw [srun_eq,srun_eq]
  apply PCMTotalSerial.base_frozen
  rwa [←srun_eq]

theorem crop (P:Search)(F:Word)(T t:Nat)(ht:P.q≤(srun P F T t).state):
    ∃ u,u≤t ∧ srun P F T u=srun P F T t ∧ ∀ j<u,(srun P F T j).state<P.q:=by
  let p:Nat→Prop:=fun j=>P.q≤(srun P F T j).state
  have hx:∃ j,p j:=⟨t,ht⟩
  let u:=Nat.find hx
  have hu:u≤t:=Nat.find_min' hx ht
  have ht':p u:=Nat.find_spec hx
  refine ⟨u,hu,?_,?_⟩
  · rw [show t=u+(t-u) by omega,frozen P F T u (t-u) ht']
  · intro j hj
    exact Nat.lt_of_not_ge (Nat.find_min hx hj)

theorem actual_gate (P:Search)(d:Nat)
    (H:∀ w T,(w.length+2)^d≤T→∃ t≤(w.length+2)^d,
       (PCMNormalizeSearch.baseRun P w T t).state=P.q ∧
       (PCMNormalizeSearch.baseRun P w T t).output=mark [PCMDynamicRFull.gate (strip w)])
    (r m:Nat)(F a:Word)(T:Nat)
    (hT:(query r m F a).length+1+((query r m F a).length+2)^d≤T):
    let w:=query r m F a
    ∃ u≤(w.length+2)^d,∃ z,
      iter (step .decision (some (code (spec P))) F) (seedCfg T 0 0 (w.length+1) w) u=z ∧
      z.state=(if PCMFixedLane.RLane r m (mark F) (mark a) then (spec P).q else (spec P).q+1) ∧
      z.workCells.getD 4 []=tally T (w.length+1+u) ∧ z.workHeads.getD 4 0=w.length+1+u+1:=by
  intro w
  change w.length+1+(w.length+2)^d≤T at hT
  obtain ⟨t,ht,hs,ho⟩:=H w T (by omega)
  rw [←srun_eq] at hs ho
  obtain ⟨u,hu,he,hl⟩:=crop P w T t (by rw [hs])
  refine ⟨u,hu.trans ht,lift P T w 0 (w.length+1+u) (srun P w T u),?_,?_,rfl,rfl⟩
  · rw [seeded P w T (w.length+1) (by omega)]
    exact whole P w F T 0 (w.length+1) u (by omega) (by omega) (by omega) hl
  · have hg:PCMDynamicRFull.gate (strip w)=PCMFixedLane.RLane r m (mark F) (mark a):=by
      dsimp [w]
      rw [PCMRawFrameComplete.query_exact]
      simp [strip,unmark_mark,PCMDynamicRFull.gate_exact]
    rw [he]
    change mapped P (srun P w T t).state (firstFlag (srun P w T t).output)=_
    rw [hs,ho,hg]
    cases PCMFixedLane.RLane r m (mark F) (mark a)<;>simp [mapped,firstFlag,mark,spec]

#print axioms whole
#print axioms actual_gate
end ATG.PaperII.PCMRawFrameTallyWhole
