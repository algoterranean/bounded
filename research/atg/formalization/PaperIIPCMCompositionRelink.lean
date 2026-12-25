import PaperIIPCMCompositionPipeline
import PaperIIPCMPackedDrainList

/-! Actual single outer native search phase list for generator, packed
reset, second-source substitution, four skips, and output drain.
The full physical phase executions are linked in chronology, with
the same physical timer and packed tape orientation at each handoff. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.PCMCompositionRelink
open PaperI.Native
open PCMSearchTwin (cfg code)
open PCMCompositionPhases (silentTwin silentCounter liftTwin liftCounter)
open PCMCompositionPipeline (Search gen second)
open PCMNativePhaseList (Phase offset spec width transfer)
open PCMSearchPhase (cfg2 run)
open PCMFiveSector renaming offset -> sectorOffset
open PCMClockSplice (Good zeroTape zero_good tape_good)
open PCMSearchBuffer (srun)
open PCMCutoff (iter iter_add)

def firstPhase (P : Search) (d : Nat) : Phase := (silentTwin (gen P d),false)
def resetPhase (M : Bool) : Phase := (silentCounter SourcePackedResetFive.resetSpec,M)
def secondPhase (Q : Search) (M : Bool) : Phase := (silentCounter (second Q),M)
def pre (P Q : Search) (d : Nat) : List Phase :=
  [firstPhase P d,resetPhase (PCMTwoClockWrapper.swap d),secondPhase Q (PCMTwoClockWrapper.swap d)]

def stages (P Q : Search) (d : Nat) : List Phase :=
  pre P Q d++PCMPackedDrainList.suffix (PCMTwoClockWrapper.swap d)

theorem firstTransfer (P : Search) (d : Nat) (post : List Phase) (X : Word)
    (T n h k : Nat) (A B : List Nat) (M : Bool)
    (hr:iter (step .decision (some (PCMDecisionTwin.code (gen P d))) X)
      (initial .decision (some (PCMDecisionTwin.code (gen P d))) T) n=
      PCMReuseTwin.cfg2 M T (gen P d).q h 0 k A B) :
    ∃ t≤n,iter (step .search (some (code (spec (firstPhase P d::post)))) X)
      (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) t=
      cfg2 M T (offset [firstPhase P d]) h 0 k A B [] := by
  rw [PCMDecisionTwin.initial_cfg] at hr
  change iter (step .decision (some (PCMDecisionTwin.code (gen P d))) X) (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) n=_ at hr
  have hs:=PCMCompositionPhases.twinRun (gen P d) X T 0 0 0 0 n (zeroTape T) (zeroTape T) [] (zero_good _) (zero_good _)
  change run (firstPhase P d).1 X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n=
    liftTwin T [] (iter (step .decision (some (PCMDecisionTwin.code (gen P d))) X)
      (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) n) at hs
  rw [hr] at hs
  cases M with
  | false =>
    change run (firstPhase P d).1 X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n=
      cfg T (firstPhase P d).1.q h 0 k A B [] at hs
    obtain ⟨t,ht,htRun⟩:=transfer [] (firstPhase P d) post X T 0 0 0 n h 0 k (zeroTape T) (zeroTape T) A B [] [] (zero_good _) (zero_good _) hs
    exact ⟨t,ht,htRun⟩
  | true =>
    change run (firstPhase P d).1 X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n=
      cfg T (firstPhase P d).1.q h k 0 B A [] at hs
    obtain ⟨t,ht,htRun⟩:=transfer [] (firstPhase P d) post X T 0 0 0 n h k 0 (zeroTape T) (zeroTape T) B A [] [] (zero_good _) (zero_good _) hs
    exact ⟨t,ht,htRun⟩

theorem actualPipeline (P Q : Search) (d : Nat) (X F Y : Word) (T n : Nat)
    (hT:sectorOffset 0 ((X.length+2)^d) 5≤T)
    (hP:(srun P X ((X.length+2)^d) ((X.length+2)^d-1)).state=P.q)
    (hF:(srun P X ((X.length+2)^d) ((X.length+2)^d-1)).output=F)
    (hQ:(srun Q F ((X.length+2)^d) n).state=Q.q) (hY:(srun Q F ((X.length+2)^d) n).output=Y)
    (hn:n≤(X.length+2)^d) :
    let b:=X.length+2
    let L:=b^d
    ∃ t z,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+
        (20*L+56)+n*(40*L+152)+8*L+2*Y.length+25 ∧
      iter (step .search (some (code (spec (stages P Q d)))) X)
        (initial .search (some (code (spec (stages P Q d)))) T) t=z ∧
      z.state=(spec (stages P Q d)).q ∧ z.output=mark Y := by
  intro b L
  let M:=PCMTwoClockWrapper.swap d
  let p:=firstPhase P d
  let r:=resetPhase M
  let s:=secondPhase Q M
  let post:=PCMPackedDrainList.suffix M
  let full:=[p,r,s]++post
  let timer:=PCMRight.tape T L
  obtain ⟨t1,t3,k,x,A,B,C,ht1,ht3,hx,hYlen,hr,resetRun,secondRun,sects,Sout,gA,gB,gC⟩:=
    PCMCompositionPipeline.physical_pipeline P Q d X F Y T n hT hP hF hQ hY hn
  have gTimer:Good timer:=tape_good _ _
  obtain ⟨u,hu,huRun⟩:=firstTransfer P d (r::s::post) X T t1 x k A timer M hr
  have hreset:=PCMCompositionPhases.oneRun SourcePackedResetFive.resetSpec X T 0 x 0 k (20*L+56) A timer [] gA gTimer
  rw [resetRun,PCMCompositionPhases.liftCounter_cfg] at hreset
  obtain ⟨v,hv,hvRun⟩:=transfer [p] r (s::post) X T x 0 k (20*L+56) x 0 k A timer B timer [] [] gA gTimer hreset
  have hsecond:=PCMCompositionPhases.oneRun (second Q) X T 0 x 0 k t3 B timer [] gB gTimer
  rw [secondRun,PCMCompositionPhases.liftCounter_cfg] at hsecond
  obtain ⟨w,hw,hwRun⟩:=transfer [p,r] s post X T x 0 k t3 x 0 k B timer C timer [] [] gB gTimer hsecond
  obtain ⟨v4,hv4,hv4Run⟩:=PCMPackedDrainList.drainSuffix [p,r,s] M X T L x k C timer Y hx gC gTimer hYlen sects Sout
  let f:=step .search (some (code (spec full))) X
  let c0:=cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []
  have hu':iter f c0 u=cfg2 M T (offset [p]) x 0 k A timer []:=huRun
  have hv':iter f (cfg2 M T (offset [p]) x 0 k A timer []) v=cfg2 M T (offset [p,r]) x 0 k B timer []:=hvRun
  have hw':iter f (cfg2 M T (offset [p,r]) x 0 k B timer []) w=cfg2 M T (offset [p,r,s]) x 0 k C timer []:=hwRun
  have h4':iter f (cfg2 M T (offset [p,r,s]) x 0 k C timer []) v4=
    cfg2 M T (width full) x (PCMVirtualSector.cell (sectorOffset 0 L 4) Y.length) k C timer (mark Y):=hv4Run
  let z:=cfg2 M T (width full) x (PCMVirtualSector.cell (sectorOffset 0 L 4) Y.length) k C timer (mark Y)
  have hrun:iter f c0 (u+v+w+v4)=z:=by
    rw [iter_add f c0 (u+v+w) v4,iter_add f c0 (u+v) w,iter_add f c0 u v,hu',hv',hw',h4']
  change t1≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at ht1
  change t3≤n*(40*L+152) at ht3
  refine ⟨u+v+w+v4,z,by omega,?_,?_,?_⟩
  · rw [PCMSearchTwin.initial_cfg];exact hrun
  · change z.state=width full
    exact PCMRunSearchFull.cfg2_search_state _ _ _ _ _ _ _ _ _
  · change z.output=mark Y
    exact PCMRunSearchFull.cfg2_search_output _ _ _ _ _ _ _ _ _

#print axioms firstTransfer
#print axioms actualPipeline
end ATG.PaperII.PCMCompositionRelink
