import PaperIIPCMTablesCyclicTransfer
import PaperIIPCMCompositionPipeline
/-! The actual source/body segment for one table entry. The genuine
normalized source runs on the current unary Ready track; its actual
output cells become one nested-list frame; the physical head returns
to origin and the consumed output and old work are erased. Current
unary input and actual timer remain unchanged. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMTablesBodyFull
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMCompositionPhases (silentCounter)
open PCMCutoff (iter iter_add)
open PCMSimulatedPrefix (H D)
open SourceVirtualReady (Ready)
open SourceVirtualInput (inputTape originTape)
open PCMTablesUnaryGrow (unary)
open PCMTablesEncoding (frame)
open PCMSearchBuffer (srun buffer)
abbrev Search:=PCMSearchTwin.Spec

def sourcePhase (P:Search) (M:Bool):Phase :=
  (silentCounter (PCMCompositionPipeline.second P),M)
def backPhase (M:Bool):Phase:=(silentCounter (PCMTablesBackMany.spec 4),M)
def clearPhase (M:Bool):Phase:=(silentCounter PCMTablesClear.resetSpec,M)
def phases (P:Search) (M:Bool):List Phase :=
  [sourcePhase P M]++List.replicate 4 (PCMPackedDrainList.skipPhase M)++
    [PCMPackedDrainList.advancePhase M]++PCMTablesFrameFull.phases M++[backPhase M,clearPhase M]

theorem bodySegment (pre post:List Phase) (P:Search) (M:Bool) (X Y:Word)
    (T h L l i n:Nat) (A B:List Nat) (prior:Word)
    (hh:h≤X.length+1) (hi:i+1≤L) (hn:n≤L) (gB:Good B)
    (ready:Ready A 0 L (unary i))
    (hs:(srun P (unary i) L n).state=P.q)
    (hy:(srun P (unary i) L n).output=Y) :
    ∃ t C,t≤n*(40*L+152)+36*L+8*Y.length+117 ∧
      iter (step .search (some (code (spec (pre++phases P M++post)))) X)
        (cfg2 M T (offset pre) h 0 l A B prior) t=
      cfg2 M T (offset (pre++phases P M)) h 0 l C B (prior++frame Y) ∧
      Ready C 0 L (unary i) ∧ Y.length≤L := by
  let p:=sourcePhase P M
  let q:=PCMPackedDrainList.skipPhase M
  let r:=PCMPackedDrainList.advancePhase M
  let back:=backPhase M
  let clear:=clearPhase M
  let pre1:=pre++[p]
  let pre2:=pre1++List.replicate 4 q
  let pre3:=pre2++[r]
  let pre4:=pre3++PCMTablesFrameFull.phases M
  let pre5:=pre4++[back]
  let pre6:=pre5++[clear]
  let full:=pre++phases P M++post
  have hF:(unary i).length+1≤L:=by simpa [unary] using hi
  obtain ⟨u,C,hu,hSource,pack⟩:=SourceVirtualPhysicalRun.physical_prefix P (unary i) X L h T 0 n A hF hh hn
      (SourceVirtualReady.ready_pack P (unary i) X L h 0 A ready)
  let v:=SourceVirtualWhole.run P (unary i) X L h n
  obtain ⟨hstate,hinput,h2,h3,h4,hc2,hc3,hc4⟩:=SourceVirtualWhole.exact_output P (unary i) X L h n hF hh hn
  change v.state=(srun P (unary i) L n).state at hstate
  rw [hs] at hstate
  have hd:PCMSourceSimulator.dest (SourceVirtualInput.spec P) P.q=(PCMCompositionPipeline.second P).q:=by
    have hq:(SourceVirtualInput.spec P).q=P.q:=rfl
    simp [PCMSourceSimulator.dest,hq,PCMCompositionPipeline.second,PCMSourceSimulator.spec]
  change iter _ _ u=PCMDecisionCounter.cfg T (PCMSourceSimulator.dest (SourceVirtualInput.spec P) v.state) h 0 C at hSource
  rw [hstate,hd] at hSource
  change iter (step .decision (some (PCMDecisionCounter.code (PCMCompositionPipeline.second P))) X)
    (PCMDecisionCounter.cfg T 0 h 0 A) u=PCMDecisionCounter.cfg T (PCMCompositionPipeline.second P).q h 0 C at hSource
  have hgood:Good C:=(pack 0 (by decide)).good
  have SOut:=pack 4 (by decide)
  change Sector C (sectorOffset 0 L 4) L (v.workHeads.getD 4 0) (fun j=>(v.workCells.getD 4 []).getD j 0) at SOut
  change v.workHeads.getD 4 0=(srun P (unary i) L n).output.length at h4
  change v.workCells.getD 4 []=buffer L (srun P (unary i) L n).output at hc4
  rw [h4,hc4,hy] at SOut
  have hY:Y.length≤L:=SOut.head
  have hsrc:=PCMCompositionPhases.oneRun (PCMCompositionPipeline.second P) X T 0 h 0 l u A B prior ready.work0.good gB
  unfold PCMCompositionPhases.counterRun at hsrc
  rw [hSource,PCMCompositionPhases.liftCounter_cfg] at hsrc
  obtain ⟨t,ht,hT⟩:=transfer pre p (List.replicate 4 q++[r]++PCMTablesFrameFull.phases M++[back,clear]++post)
    X T h 0 l u h 0 l A B C B prior prior ready.work0.good gB hsrc
  have sec:∀ j<4,∃ h' D',Sector C (sectorOffset 0 L (0+j)) L h' D':=by
    intro j hj
    exact ⟨H v j,D v j,by simpa using pack j (by omega)⟩
  obtain ⟨w,hw,hW⟩:=PCMPackedDrainList.skipMany pre1 ([r]++PCMTablesFrameFull.phases M++[back,clear]++post)
    M X T L h l 0 4 C B prior hh hgood gB sec
  have hadv:run r.1 X (cfg T 0 h (sectorOffset 0 L 4) l C B prior) 3=
      cfg T r.1.q h (cell (sectorOffset 0 L 4) 0) l C B prior:=by
    simpa [r,PCMPackedDrainList.advancePhase,PCMPackedDrainList.advanceSpec,cell] using
      PCMPackedDrainList.advanceRun X T h (sectorOffset 0 L 4) l 3 C B prior (by decide) hh hgood gB
  obtain ⟨a,ha,hA⟩:=transfer pre2 r (PCMTablesFrameFull.phases M++[back,clear]++post)
    X T h (sectorOffset 0 L 4) l 3 h (cell (sectorOffset 0 L 4) 0) l C B C B prior prior hgood gB hadv
  obtain ⟨f,hf,hFrame⟩:=PCMTablesFrameFull.frameCycle pre3 ([back,clear]++post) M X T
    (sectorOffset 0 L 4) L h l C B Y prior hh gB hY SOut
  have hback:=PCMTablesBackMany.backAll 4 X T h 0 L C (H v) (D v) pack (by decide) hh
  have hb:=PCMCompositionPhases.oneRun (PCMTablesBackMany.spec 4) X T 0 h (sectorOffset 0 L 4) l
    (4*(2*L+6)+1) C B (prior++frame Y) hgood gB
  unfold PCMCompositionPhases.counterRun at hb
  rw [hback,PCMCompositionPhases.liftCounter_cfg] at hb
  obtain ⟨b,hbnd,hB⟩:=transfer pre4 back (clear::post) X T h (sectorOffset 0 L 4) l
    (4*(2*L+6)+1) h 0 l C B C B (prior++frame Y) (prior++frame Y) hgood gB hb
  have hd2:∀ j≤L,D v 2 j=(inputTape L (unary i)).getD j 0:=by
    intro j hj
    change (v.workCells.getD 2 []).getD j 0=_
    rw [hc2]
  have hd3:∀ j≤L,D v 3 j=(originTape L).getD j 0:=by
    intro j hj
    change (v.workCells.getD 3 []).getD j 0=_
    rw [hc3]
  obtain ⟨hClear,ready'⟩:=PCMTablesIterationReady.clear_ready X T h 0 L i C (H v) (D v) pack hh hd2 hd3
  let E:=PCMTablesClear.reset C 0 L 5
  have hcl:=PCMCompositionPhases.oneRun PCMTablesClear.resetSpec X T 0 h 0 l (20*L+56) C B (prior++frame Y) hgood gB
  unfold PCMCompositionPhases.counterRun at hcl
  rw [hClear,PCMCompositionPhases.liftCounter_cfg] at hcl
  obtain ⟨z,hz,hZ⟩:=transfer pre5 clear post X T h 0 l (20*L+56)
    h 0 l C B E B (prior++frame Y) (prior++frame Y) hgood gB hcl
  let G:=step .search (some (code (spec full))) X
  have ht':iter G (cfg2 M T (offset pre) h 0 l A B prior) t=
      cfg2 M T (offset pre1) h 0 l C B prior:=by
    simpa [G,full,phases,p,q,r,back,clear,pre1,List.append_assoc] using hT
  have hw':iter G (cfg2 M T (offset pre1) h 0 l C B prior) w=
      cfg2 M T (offset pre2) h (sectorOffset 0 L 4) l C B prior:=by
    simpa [G,full,phases,p,q,r,back,clear,pre1,pre2,sectorOffset,List.append_assoc] using hW
  have ha':iter G (cfg2 M T (offset pre2) h (sectorOffset 0 L 4) l C B prior) a=
      cfg2 M T (offset pre3) h (cell (sectorOffset 0 L 4) 0) l C B prior:=by
    simpa [G,full,phases,p,q,r,back,clear,pre1,pre2,pre3,List.append_assoc] using hA
  have hf':iter G (cfg2 M T (offset pre3) h (cell (sectorOffset 0 L 4) 0) l C B prior) f=
      cfg2 M T (offset pre4) h (sectorOffset 0 L 4) l C B (prior++frame Y):=by
    simpa [G,full,phases,p,q,r,back,clear,pre1,pre2,pre3,pre4,List.append_assoc] using hFrame
  have hb':iter G (cfg2 M T (offset pre4) h (sectorOffset 0 L 4) l C B (prior++frame Y)) b=
      cfg2 M T (offset pre5) h 0 l C B (prior++frame Y):=by
    simpa [G,full,phases,p,q,r,back,clear,pre1,pre2,pre3,pre4,pre5,List.append_assoc] using hB
  have hz':iter G (cfg2 M T (offset pre5) h 0 l C B (prior++frame Y)) z=
      cfg2 M T (offset pre6) h 0 l E B (prior++frame Y):=by
    simpa [G,full,phases,p,q,r,back,clear,pre1,pre2,pre3,pre4,pre5,pre6,List.append_assoc] using hZ
  refine ⟨t+w+a+f+b+z,E,by omega,?_,ready',hY⟩
  change iter G _ _=_
  rw [iter_add,iter_add,iter_add,iter_add,iter_add,ht',hw',ha',hf',hb',hz']
  simp [pre6,pre5,pre4,pre3,pre2,pre1,phases,p,q,r,back,clear,List.append_assoc]
#print axioms bodySegment
end ATG.PaperII.PCMTablesBodyFull
