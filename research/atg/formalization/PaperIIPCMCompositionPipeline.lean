import PaperIIPCMNativePhaseList
import PaperIISourceGeneratedFullPacked
import PaperIISourcePackedResetReady

/-! Actual chronological physical pipeline for generated input.
The first genuine source output becomes read-only virtual input.
Physical reset clears actual old work sectors only, keeps the
generated input and origin tracks, and the second genuine packed
source executes from that true Ready configuration. The final
output sector stores the genuine second source output. This theorem
exhibits exact native phase runs, not a hidden generated-word oracle. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.PCMCompositionPipeline
open PaperI.Native
open PCMFiveSector (offset Packed)
open PCMVirtualSector (Sector)
open PCMSimulatedPrefix (srcRun H D)
open PCMSearchBuffer (srun buffer)
open SourceVirtualInput (inputTape originTape)
open PCMClockSplice (Good zeroTape tape_good)
open PCMCompositionPhases (silentTwin silentCounter counterRun liftCounter liftTwin)
open PCMSearchPhase (run cfg2)
open PCMNativePhaseList (Phase)
open PCMCutoff (iter)
abbrev Search:=PCMSearchTwin.Spec

def gen (P : Search) (d : Nat) : PCMDecisionTwin.Spec :=
  PCMTwoClockWrapper.spec (SourceGeneratorWire.spec P) d

def second (Q : Search) : PCMDecisionCounter.Spec :=
  PCMSourceSimulator.spec (SourceVirtualInput.spec Q)

theorem physical_pipeline (P Q : Search) (d : Nat) (X F Y : Word) (T n : Nat)
    (hT:offset 0 ((X.length+2)^d) 5≤T)
    (hP:(srun P X ((X.length+2)^d) ((X.length+2)^d-1)).state=P.q)
    (hF:(srun P X ((X.length+2)^d) ((X.length+2)^d-1)).output=F)
    (hQ:(srun Q F ((X.length+2)^d) n).state=Q.q) (hY:(srun Q F ((X.length+2)^d) n).output=Y)
    (hn:n≤(X.length+2)^d) :
    let b:=X.length+2
    let L:=b^d
    let M:=PCMTwoClockWrapper.swap d
    let timer:=PCMRight.tape T L
    ∃ t1 t3 k x A B C,
      t1≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 ∧
      t3≤n*(40*L+152) ∧ x≤X.length+1 ∧ Y.length≤L ∧
      iter (step .decision (some (PCMDecisionTwin.code (gen P d))) X)
        (initial .decision (some (PCMDecisionTwin.code (gen P d))) T) t1=
        PCMReuseTwin.cfg2 M T (gen P d).q x 0 k A timer ∧
      counterRun SourcePackedResetFive.resetSpec X (PCMDecisionCounter.cfg T 0 x 0 A) (20*L+56)=
        PCMDecisionCounter.cfg T SourcePackedResetFive.resetSpec.q x 0 B ∧
      counterRun (second Q) X (PCMDecisionCounter.cfg T 0 x 0 B) t3=
        PCMDecisionCounter.cfg T (second Q).q x 0 C ∧
      (∀ i<4,∃ h D,Sector C (offset 0 L i) L h D) ∧
      Sector C (offset 0 L 4) L Y.length (fun j=>(buffer L Y).getD j 0) ∧ Good A ∧ Good B ∧ Good C := by
  intro b L M timer
  let v:=srun P X L (L-1)
  change v.state=P.q at hP
  change v.output=F at hF
  change (srun Q F L n).state=Q.q at hQ
  change (srun Q F L n).output=Y at hY
  obtain ⟨t,k,A,ht,hflen,hr,hpack,S2,S3,S4⟩:=SourceGeneratedFullPacked.generated_all P d X T hT
  change v.output.length+1≤L at hflen
  rw [hF] at hflen S2
  have hvlen:F.length+1≤L:=hflen
  change iter (step .decision (some (PCMDecisionTwin.code (gen P d))) X)
    (initial .decision (some (PCMDecisionTwin.code (gen P d))) T) t=
    PCMReuseTwin.cfg2 M T (if v.state==P.q then (gen P d).q else (gen P d).q+1) v.inputHead 0 k A timer at hr
  rw [hP] at hr
  simp only [beq_self_eq_true,if_true] at hr
  have hx:v.inputHead≤X.length+1:=by
    exact (SourceVirtualWhole.source_inv P X L (L-1)).2.1
  let R:=SourceGeneratorWire.spec P
  let c:=srcRun R X L L
  change Packed A 0 L (H c) (D c) at hpack
  have hd2:∀ j≤L,D c 2 j=(inputTape L F).getD j 0:=by
    intro j hj
    rw [←(hpack 2 (by decide)).cells j hj,S2.cells j hj]
  have hd3:∀ j≤L,D c 3 j=(originTape L).getD j 0:=by
    intro j hj
    rw [←(hpack 3 (by decide)).cells j hj,S3.cells j hj]
  have hd4:∀ j≤L,D c 4 j=0:=by
    intro j hj
    rw [←(hpack 4 (by decide)).cells j hj,S4.cells j hj]
    simp [zeroTape]
  obtain ⟨resetRun,ready⟩:=SourcePackedResetReady.reset_ready X F T v.inputHead 0 L A (H c) (D c) hpack hx hd2 hd3 hd4
  let B:=SourcePackedResetFive.reset A 0 L 5
  change counterRun SourcePackedResetFive.resetSpec X (PCMDecisionCounter.cfg T 0 v.inputHead 0 A) (20*L+56)=
    PCMDecisionCounter.cfg T SourcePackedResetFive.resetSpec.q v.inputHead 0 B at resetRun
  obtain ⟨u,C,hu,secondRun,hfinal⟩:=SourceVirtualPhysicalRun.physical_prefix Q F X L v.inputHead T 0 n B hvlen hx hn
    (SourceVirtualReady.ready_pack Q F X L v.inputHead 0 B ready)
  obtain ⟨hs,hinput,h2,h3,h4,hc2,hc3,hc4⟩:=SourceVirtualWhole.exact_output Q F X L v.inputHead n hvlen hx hn
  let cQ:=SourceVirtualWhole.run Q F X L v.inputHead n
  change cQ.state=(srun Q F L n).state at hs
  rw [hQ] at hs
  change counterRun (second Q) X (PCMDecisionCounter.cfg T 0 v.inputHead 0 B) u=
    PCMDecisionCounter.cfg T (PCMSourceSimulator.dest (SourceVirtualInput.spec Q) cQ.state) v.inputHead 0 C at secondRun
  have hdest:PCMSourceSimulator.dest (SourceVirtualInput.spec Q) Q.q=(second Q).q:=by
    have hq:(SourceVirtualInput.spec Q).q=Q.q:=rfl
    simp [PCMSourceSimulator.dest,hq,second,PCMSourceSimulator.spec]
  rw [hs,hdest] at secondRun
  have SOut:=hfinal 4 (by decide)
  change Sector C (offset 0 L 4) L (cQ.workHeads.getD 4 0) (fun j=>(cQ.workCells.getD 4 []).getD j 0) at SOut
  change cQ.workHeads.getD 4 0=(srun Q F L n).output.length at h4
  change cQ.workCells.getD 4 []=buffer L (srun Q F L n).output at hc4
  rw [h4,hc4,hY] at SOut
  refine ⟨t,u,k,v.inputHead,A,B,C,ht,hu,hx,SOut.head,hr,resetRun,secondRun,?_,SOut,S2.good,ready.work0.good,SOut.good⟩
  intro i hi
  exact ⟨H cQ i,D cQ i,hfinal i (by omega)⟩

#print axioms physical_pipeline
end ATG.PaperII.PCMCompositionPipeline
