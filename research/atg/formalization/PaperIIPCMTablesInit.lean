import PaperIIPCMTablesLoopFull
import PaperIIPCMCompositionRelink
/-! Genuine initialization of the cyclic table on the empty unary input.
The existing packed generator actually emits the empty word, establishes
the original five physical sectors, resets their heads/work and advances
the physical original input head to position one. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMTablesInit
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
open PCMTablesUnaryGrow (unary)

def emptySource:PCMSearchTwin.Spec where
  q:=1
  action:=fun _ _ w v=>⟨1,1,w,1,v,1,0⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]

theorem empty_run (X:Word) (L n:Nat) (hn:1≤n):
    srun emptySource X L n=cfg L 1 0 0 0 (zeroTape L) (zeroTape L) [] := by
  unfold srun
  rw [PCMSearchTwin.initial_cfg]
  change iter (step .search (some (code emptySource)) X)
    (cfg L 0 0 0 0 (zeroTape L) (zeroTape L) []) n=_
  have hstep:step .search (some (code emptySource)) X (cfg L 0 0 0 0 (zeroTape L) (zeroTape L) [])=
      cfg L 1 0 0 0 (zeroTape L) (zeroTape L) []:=by
    rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (PCMClockSplice.read_good _ _ (zero_good _)) (PCMClockSplice.read_good _ _ (zero_good _))]
    simp [emptySource,moveInput,moveHead,appendAction]
  rw [show n=1+(n-1) by omega,iter_add,iter,iter,hstep]
  exact PCMSearchTwin.frozen _ _ _ _ _ _ _ _ _ _ (by decide) _

def advanceInput:PCMSearchTwin.Spec where
  q:=1
  action:=fun _ _ w v=>⟨1,2,w,1,v,1,0⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]
def first (d:Nat):Phase:=PCMCompositionRelink.firstPhase emptySource d
def clear (M:Bool):Phase:=PCMCompositionRelink.resetPhase M
def advance (M:Bool):Phase:=(advanceInput,M)
def phases (d:Nat):List Phase:=
  [first d,clear (PCMTwoClockWrapper.swap d),advance (PCMTwoClockWrapper.swap d)]

theorem advanceRun (X:Word) (T l:Nat) (A B:List Nat) (hA:Good A) (hB:Good B) :
    run advanceInput X (cfg T 0 0 0 l A B []) 1=cfg T advanceInput.q 1 0 l A B []:=by
  change step .search (some (code advanceInput)) X (cfg T 0 0 0 l A B [])=_
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (PCMClockSplice.read_good _ _ hA) (PCMClockSplice.read_good _ _ hB)]
  simp [advanceInput,moveInput,moveHead,appendAction]

theorem initSegment (post:List Phase) (d:Nat) (X:Word) (T:Nat)
    (hL:2≤(X.length+2)^d) (hT:PCMFiveSector.offset 0 ((X.length+2)^d) 5≤T):
    let b:=X.length+2
    let L:=b^d
    let M:=PCMTwoClockWrapper.swap d
    let timer:=PCMRight.tape T L
    ∃ t l A,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+
      (20*L+56)+1 ∧
      iter (step .search (some (code (spec (phases d++post)))) X)
        (initial .search (some (code (spec (phases d++post)))) T) t=
      cfg2 M T (offset (phases d)) 1 0 l A timer [] ∧ Ready A 0 L (unary 0) := by
  intro b L M timer
  let p:=first d
  let q:=clear M
  let r:=advance M
  let full:=phases d++post
  obtain ⟨t,k,A,ht,hflen,hr,hpack,S2,S3,S4⟩:=SourceGeneratedFullPacked.generated_all emptySource d X T hT
  let v:=srun emptySource X L (L-1)
  have hv:v=cfg L 1 0 0 0 (zeroTape L) (zeroTape L) []:=empty_run X L (L-1) (by change 2≤L at hL;omega)
  have hV:v.state=emptySource.q∧v.inputHead=0∧v.output=[]:=by rw [hv];exact ⟨rfl,rfl,rfl⟩
  have hs:v.state=emptySource.q:=hV.1
  have hx:v.inputHead=0:=hV.2.1
  have ho:v.output=[]:=hV.2.2
  change iter (step .decision (some (PCMDecisionTwin.code (PCMCompositionPipeline.gen emptySource d))) X)
    (initial .decision (some (PCMDecisionTwin.code (PCMCompositionPipeline.gen emptySource d))) T) t=
    PCMReuseTwin.cfg2 M T (if v.state==emptySource.q then (PCMCompositionPipeline.gen emptySource d).q else (PCMCompositionPipeline.gen emptySource d).q+1) v.inputHead 0 k A timer at hr
  rw [hs,hx] at hr
  simp only [beq_self_eq_true,if_true] at hr
  let R:=SourceGeneratorWire.spec emptySource
  let c:=srcRun R X L L
  change PCMFiveSector.Packed A 0 L (H c) (D c) at hpack
  change Sector A (PCMFiveSector.offset 0 L 2) L (v.output.length+1) (fun j=>(inputTape L v.output).getD j 0) at S2
  rw [ho] at S2
  have hd2:∀ j≤L,D c 2 j=(inputTape L (unary 0)).getD j 0:=by
    intro j hj
    rw [←(hpack 2 (by decide)).cells j hj,S2.cells j hj]
    rfl
  have hd3:∀ j≤L,D c 3 j=(originTape L).getD j 0:=by
    intro j hj;rw [←(hpack 3 (by decide)).cells j hj,S3.cells j hj]
  have hd4:∀ j≤L,D c 4 j=0:=by
    intro j hj;rw [←(hpack 4 (by decide)).cells j hj,S4.cells j hj];simp [zeroTape]
  obtain ⟨hReset,hReady⟩:=SourcePackedResetReady.reset_ready X (unary 0) T 0 0 L A (H c) (D c)
    hpack (by omega) hd2 hd3 hd4
  let C:=SourcePackedResetFive.reset A 0 L 5
  have gTimer:Good timer:=tape_good _ _
  obtain ⟨u,hu,hU⟩:=PCMCompositionRelink.firstTransfer emptySource d (q::r::post) X T t 0 k A timer M hr
  have hR:=PCMCompositionPhases.oneRun SourcePackedResetFive.resetSpec X T 0 0 0 k (20*L+56) A timer [] (hpack 0 (by decide)).good gTimer
  unfold PCMCompositionPhases.counterRun at hR
  rw [hReset,PCMCompositionPhases.liftCounter_cfg] at hR
  obtain ⟨w,hw,hW⟩:=transfer [p] q (r::post) X T 0 0 k (20*L+56) 0 0 k A timer C timer [] []
    (hpack 0 (by decide)).good gTimer hR
  obtain ⟨z,hz,hZ⟩:=transfer [p,q] r post X T 0 0 k 1 1 0 k C timer C timer [] [] hReady.work0.good gTimer
    (advanceRun X T k C timer hReady.work0.good gTimer)
  let G:=step .search (some (code (spec full))) X
  have hU':iter G (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) u=cfg2 M T (offset [p]) 0 0 k A timer []:=by
    simpa [G,full,phases,p,q,r,first] using hU
  have hW':iter G (cfg2 M T (offset [p]) 0 0 k A timer []) w=cfg2 M T (offset [p,q]) 0 0 k C timer []:=by
    simpa [G,full,phases,p,q,r] using hW
  have hZ':iter G (cfg2 M T (offset [p,q]) 0 0 k C timer []) z=cfg2 M T (offset (phases d)) 1 0 k C timer []:=by
    simpa [G,full,phases,p,q,r] using hZ
  refine ⟨u+w+z,k,C,?_,?_,hReady⟩
  · change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at ht
    omega
  · rw [PCMSearchTwin.initial_cfg]
    change iter G (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _=_
    rw [iter_add,iter_add,hU',hW',hZ']
#print axioms empty_run
#print axioms advanceRun
#print axioms initSegment
end ATG.PaperII.PCMTablesInit
