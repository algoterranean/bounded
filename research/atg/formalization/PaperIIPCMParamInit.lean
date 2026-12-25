import PaperIIPCMParamPrefix
/-! Actual packed generator initializes the reusable virtual left-field
prefix and leaves the external physical input cursor on the first bit of
the right field (or EOF). The verified reset clears source work sectors
without changing that cursor, the generated data, or timer. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMParamInit
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good zeroTape zero_good tape_good)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMCutoff (iter iter_add)
open SourceVirtualReady (Ready)
open PCMSearchBuffer (srun)
open PCMVirtualSector (Sector)
open PCMSimulatedPrefix (srcRun H D)
open SourceVirtualInput (inputTape originTape)
open PCMParamPrefix (leftPrefix bits)

def source:PCMSearchTwin.Spec:=PCMParamPrefix.spec true
def first (d:Nat):Phase:=PCMCompositionRelink.firstPhase source d
def clear (M:Bool):Phase:=PCMCompositionRelink.resetPhase M
def phases (d:Nat):List Phase:=[first d,clear (PCMTwoClockWrapper.swap d)]

theorem source_value (x u:Word) (L n:Nat) (hL:x.length<L+1) (hn:2*x.length+3≤n):
    let c:=srun source (leftPrefix x++u) L n
    c.state=source.q ∧ c.inputHead=(leftPrefix x).length+1 ∧ c.output=leftPrefix x := by
  intro c
  obtain ⟨C,gC,hC,hRun⟩:=PCMParamPrefix.full_run true x u L 0 (zeroTape L) (zeroTape L) []
    (zero_good _) (zero_good _) (by simpa [zeroTape] using hL)
  let m:=2*x.length+3
  have hRun':srun source (leftPrefix x++u) L m=cfg L 3 ((leftPrefix x).length+1) 0 0 C (zeroTape L) (leftPrefix x):=by
    unfold srun
    rw [PCMSearchTwin.initial_cfg]
    simpa [source,run,zeroTape,PCMParamPrefix.bits,m] using hRun
  have hF:srun source (leftPrefix x++u) L n=srun source (leftPrefix x++u) L m:=by
    unfold srun
    rw [show n=m+(n-m) by omega,iter_add]
    change iter _ (srun source (leftPrefix x++u) L m) _=srun source (leftPrefix x++u) L m
    rw [hRun']
    exact PCMSearchTwin.frozen _ _ _ _ _ _ _ _ _ _ (by change 3≤3;omega) _
  change c.state=source.q ∧ c.inputHead=_ ∧ c.output=_
  rw [show c=srun source (leftPrefix x++u) L n from rfl,hF,hRun']
  exact ⟨rfl,rfl,rfl⟩

theorem initSegment (post:List Phase) (d:Nat) (x u:Word) (T:Nat)
    (hL:2*x.length+4≤((leftPrefix x++u).length+2)^d)
    (hT:PCMFiveSector.offset 0 (((leftPrefix x++u).length+2)^d) 5≤T):
    let X:=leftPrefix x++u
    let b:=X.length+2
    let L:=b^d
    let M:=PCMTwoClockWrapper.swap d
    let timer:=PCMRight.tape T L
    ∃ t l A,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+(20*L+56) ∧
      iter (step .search (some (code (spec (phases d++post)))) X)
        (initial .search (some (code (spec (phases d++post)))) T) t=
      cfg2 M T (offset (phases d)) ((leftPrefix x).length+1) 0 l A timer [] ∧
      Ready A 0 L (leftPrefix x) := by
  intro X b L M timer
  let V:=leftPrefix x
  have hCap:2*x.length+4≤L:=hL
  have hx:V.length+1≤X.length+1:=by dsimp [X,V];simp
  let p:=first d
  let q:=clear M
  let full:=phases d++post
  obtain ⟨t,k,A,ht,hflen,hr,hpack,S2,S3,S4⟩:=SourceGeneratedFullPacked.generated_all source d X T hT
  let v:=srun source X L (L-1)
  obtain ⟨hs,hv,ho⟩:=source_value x u L (L-1) (by omega) (by omega)
  change v.state=source.q at hs
  change v.inputHead=V.length+1 at hv
  change v.output=V at ho
  change iter (step .decision (some (PCMDecisionTwin.code (PCMCompositionPipeline.gen source d))) X)
    (initial .decision (some (PCMDecisionTwin.code (PCMCompositionPipeline.gen source d))) T) t=
      PCMReuseTwin.cfg2 M T (if v.state==source.q then (PCMCompositionPipeline.gen source d).q else (PCMCompositionPipeline.gen source d).q+1) v.inputHead 0 k A timer at hr
  rw [hs,hv] at hr
  simp only [beq_self_eq_true,if_true] at hr
  let R:=SourceGeneratorWire.spec source
  let c:=srcRun R X L L
  change PCMFiveSector.Packed A 0 L (H c) (D c) at hpack
  change Sector A (PCMFiveSector.offset 0 L 2) L (v.output.length+1) (fun j=>(inputTape L v.output).getD j 0) at S2
  rw [ho] at S2
  have hd2:∀ j≤L,D c 2 j=(inputTape L V).getD j 0:=by
    intro j hj
    rw [←(hpack 2 (by decide)).cells j hj,S2.cells j hj]
  have hd3:∀ j≤L,D c 3 j=(originTape L).getD j 0:=by
    intro j hj;rw [←(hpack 3 (by decide)).cells j hj,S3.cells j hj]
  have hd4:∀ j≤L,D c 4 j=0:=by
    intro j hj;rw [←(hpack 4 (by decide)).cells j hj,S4.cells j hj];simp [zeroTape]
  obtain ⟨hReset,hReady⟩:=SourcePackedResetReady.reset_ready X V T (V.length+1) 0 L A (H c) (D c)
    hpack hx hd2 hd3 hd4
  let C:=SourcePackedResetFive.reset A 0 L 5
  have gTimer:Good timer:=tape_good _ _
  obtain ⟨z,hz,hZ⟩:=PCMCompositionRelink.firstTransfer source d (q::post) X T t (V.length+1) k A timer M hr
  have hR:=PCMCompositionPhases.oneRun SourcePackedResetFive.resetSpec X T 0 (V.length+1) 0 k (20*L+56) A timer [] (hpack 0 (by decide)).good gTimer
  unfold PCMCompositionPhases.counterRun at hR
  rw [hReset,PCMCompositionPhases.liftCounter_cfg] at hR
  obtain ⟨w,hw,hW⟩:=transfer [p] q post X T (V.length+1) 0 k (20*L+56) (V.length+1) 0 k A timer C timer [] []
    (hpack 0 (by decide)).good gTimer hR
  let G:=step .search (some (code (spec full))) X
  have hZ':iter G (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) z=cfg2 M T (offset [p]) (V.length+1) 0 k A timer []:=by
    simpa [G,full,phases,p,q,first] using hZ
  have hW':iter G (cfg2 M T (offset [p]) (V.length+1) 0 k A timer []) w=
      cfg2 M T (offset (phases d)) (V.length+1) 0 k C timer []:=by
    simpa [G,full,phases,p,q] using hW
  refine ⟨z+w,k,C,?_,?_,hReady⟩
  · change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at ht
    omega
  · rw [PCMSearchTwin.initial_cfg]
    change iter G (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _=_
    rw [iter_add,hZ',hW']
#print axioms source_value
#print axioms initSegment
end ATG.PaperII.PCMParamInit
