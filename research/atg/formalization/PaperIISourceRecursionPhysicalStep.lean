import PaperIISourceRecursionVirtualRun
import PaperIISourceRecursionReset
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.SourceRecursionPhysical
open PaperI.Native SourceRecursionShift SourceRecursionVirtualRun
open PCMClockSplice (Good)
open PCMSimulatedPrefix (H D packed_congr)
open PCMFiveSector (Packed offset scanValue)
open PCMFiveWrites (heads vals editAll)
open PCMSourceSimulator (dest readBase rowId writes sourceRow)
open SourceVirtualPackedRelation (arbitrary_relation)
open PCMDecisionCounter (cfg)
open PCMCutoff (iter iter_add)

/-- Generic actual packed one-work simulation step, now valid from an
arbitrary well-shaped virtual configuration, with true selected row
and externally stationary head as a consequence rather than an oracle. -/
theorem packed_step (P:DSpec) (F:Word) (L T ext b:Nat) (c c':Config) (A:List Nat)
    (hc:Shape L ext c) (hc':Shape L ext c') (he:ext≤F.length+1)
    (hs:c.state<P.q) (hstep:step .decision (some (PCMDecisionFull.code P)) F c=c')
    (pack:Packed A b L (H c) (D c)):
    ∃ u B,u≤40*L+152 ∧
      iter (step .decision (some (PCMDecisionCounter.code (PCMSourceSimulator.spec P))) F)
        (cfg T (dest P c.state) ext b A) u=cfg T (dest P c'.state) ext b B ∧
      Packed B b L (H c') (D c') := by
  obtain ⟨s,k,l,m,n,p,X,Y,Z,E,V,hcfg,hk,hl,hm,hn,hp,hXl,hYl,hZl,hEl,hVl,hX,hY,hZ,hE,hV⟩:=hc
  let r:=rowId c.state (inputSymbol F ext) (scanValue (H c) (D c) 5)
  let W:=writes P r
  have hS:s<P.q:=by rw [hcfg] at hs;exact hs
  have hre:=arbitrary_relation P F L s ext k l m n p X Y Z E V hS hk hl hm hn hp hXl hYl hZl hEl hVl hX hY hZ hE hV
  have hr':c'.state=(sourceRow P r).dest ∧ c'.inputHead=moveInput F.length ext (sourceRow P r).inputMove ∧
      (∀ i<5,H c' i=heads W (H c) 5 i) ∧
      (∀ i<5,∀ j≤L,D c' i j=vals W (H c) (D c) 5 i j) := by
    dsimp [r,W]
    rw [←hstep,hcfg]
    exact hre
  obtain ⟨hstate,hinput,hhead,hdata⟩:=hr'
  have hmoves:∀ i<5,moveHead (H c i) (W.dir i)≤L:=by
    intro i hi
    have hh:=hhead i hi
    rw [heads,if_pos hi] at hh
    rw [←hh]
    exact shape_heads _ _ _ hc' _ hi
  obtain ⟨u,hu,hphys,hpack⟩:=PCMSourceSimulator.simulated_step
    P F T c.state ext b L A (H c) (D c) pack hs he hmoves
  have hinput':c'.inputHead=ext:=shape_input _ _ _ hc'
  rw [hinput'] at hinput
  refine ⟨u,editAll W b L (H c) A 5,hu,?_,?_⟩
  · rw [dest,if_pos hs]
    change _=cfg T (dest P (sourceRow P r).dest) (moveInput F.length ext (sourceRow P r).inputMove)
      b (editAll W b L (H c) A 5) at hphys
    rw [←hinput,←hstate] at hphys
    exact hphys
  · exact packed_congr hpack (fun i hi=>(hhead i hi).symm) (fun i hi j hj=>(hdata i hi j hj).symm)


end ATG.PaperII.SourceRecursionPhysical
#print axioms ATG.PaperII.SourceRecursionPhysical.packed_step
