import PaperIIPCMParamInit
import PaperIIPCMTablesTailFull
import PaperIISourceRecursionVirtualRun
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceRecursionInit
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

def advanceInput : PCMSearchTwin.Spec where
  q:=1
  action:=fun _ _ w v=>⟨1,2,w,1,v,1,0⟩
  pos:=by decide
  legal:=by intros;simp_all

theorem advance_run (X:Word)(T k l:Nat)(A B:List Nat)(out:Word)(gA:Good A)(gB:Good B):
    run advanceInput X (cfg T 0 0 k l A B out) 1=cfg T 1 1 k l A B out:=by
  change step .search (some (code advanceInput)) X (cfg T 0 0 k l A B out)=_
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (PCMClockSplice.read_good _ _ gA) (PCMClockSplice.read_good _ _ gB)]
  simp [advanceInput,moveInput,moveHead,appendAction]

def phases (P:PCMSearchTwin.Spec)(d:Nat):List Phase :=
  let M:=PCMTwoClockWrapper.swap d
  [PCMCompositionRelink.firstPhase P d,PCMCompositionRelink.resetPhase M,
    PCMTablesTailFull.rewindPhase M,(advanceInput,M)]

/-- The genuine arbitrary generator's stored raw output is reset to virtual
input slot2; the physical external cursor is rewound to first bit. -/
theorem initSegment (P:PCMSearchTwin.Spec)(d:Nat)(X F:Word)(T:Nat)(post:List Phase)
    (hT:PCMFiveSector.offset 0 ((X.length+2)^d) 5≤T)
    (hP:(srun P X ((X.length+2)^d) ((X.length+2)^d-1)).state=P.q)
    (hF:(srun P X ((X.length+2)^d) ((X.length+2)^d-1)).output=F):
    let b:=X.length+2
    let L:=b^d
    let M:=PCMTwoClockWrapper.swap d
    let timer:=PCMRight.tape T L
    ∃ t l A,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+
          (20*L+56)+X.length+3 ∧
      iter (step .search (some (code (spec (phases P d++post)))) X)
        (initial .search (some (code (spec (phases P d++post)))) T) t=
      cfg2 M T (offset (phases P d)) 1 0 l A timer [] ∧
      Ready A 0 L F ∧ F.length+1≤L := by
  intro b L M timer
  let p:=PCMCompositionRelink.firstPhase P d
  let q:=PCMCompositionRelink.resetPhase M
  let r:=PCMTablesTailFull.rewindPhase M
  let s:Phase:=(advanceInput,M)
  let full:=phases P d++post
  obtain ⟨t,k,A,ht,hflen,hr,hpack,S2,S3,S4⟩:=SourceGeneratedFullPacked.generated_all P d X T hT
  let v:=srun P X L (L-1)
  change v.state=P.q at hP
  change v.output=F at hF
  change v.output.length+1≤L at hflen
  rw [hF] at hflen
  have hv:v.inputHead≤X.length+1:=(SourceVirtualWhole.source_inv P X L (L-1)).2.1
  change iter (step .decision (some (PCMDecisionTwin.code (PCMCompositionPipeline.gen P d))) X)
    (initial .decision (some (PCMDecisionTwin.code (PCMCompositionPipeline.gen P d))) T) t=
      PCMReuseTwin.cfg2 M T (if v.state==P.q then (PCMCompositionPipeline.gen P d).q else (PCMCompositionPipeline.gen P d).q+1) v.inputHead 0 k A timer at hr
  rw [hP] at hr
  simp only [beq_self_eq_true,if_true] at hr
  let R:=SourceGeneratorWire.spec P
  let c:=srcRun R X L L
  change PCMFiveSector.Packed A 0 L (H c) (D c) at hpack
  change Sector A (PCMFiveSector.offset 0 L 2) L (v.output.length+1) (fun j=>(inputTape L v.output).getD j 0) at S2
  rw [hF] at S2
  have hd2:∀ j≤L,D c 2 j=(inputTape L F).getD j 0:=by
    intro j hj;rw [←(hpack 2 (by decide)).cells j hj,S2.cells j hj]
  have hd3:∀ j≤L,D c 3 j=(originTape L).getD j 0:=by
    intro j hj;rw [←(hpack 3 (by decide)).cells j hj,S3.cells j hj]
  have hd4:∀ j≤L,D c 4 j=0:=by
    intro j hj;rw [←(hpack 4 (by decide)).cells j hj,S4.cells j hj];simp [zeroTape]
  obtain ⟨hReset,hReady⟩:=SourcePackedResetReady.reset_ready X F T v.inputHead 0 L A (H c) (D c)
    hpack hv hd2 hd3 hd4
  let C:=SourcePackedResetFive.reset A 0 L 5
  have gTimer:Good timer:=tape_good _ _
  obtain ⟨z,hz,hZ⟩:=PCMCompositionRelink.firstTransfer P d (q::r::s::post) X T t v.inputHead k A timer M hr
  have hR:=PCMCompositionPhases.oneRun SourcePackedResetFive.resetSpec X T 0 v.inputHead 0 k (20*L+56) A timer [] (hpack 0 (by decide)).good gTimer
  unfold PCMCompositionPhases.counterRun at hR
  rw [hReset,PCMCompositionPhases.liftCounter_cfg] at hR
  obtain ⟨w,hw,hW⟩:=transfer [p] q (r::s::post) X T v.inputHead 0 k (20*L+56) v.inputHead 0 k A timer C timer [] []
    (hpack 0 (by decide)).good gTimer hR
  obtain ⟨a,ha,hA⟩:=transfer [p,q] r (s::post) X T v.inputHead 0 k (v.inputHead+1) 0 0 k
    C timer C timer [] [] hReady.work0.good gTimer
    (PCMTablesTailFull.rewindRun X T v.inputHead 0 k C timer [] hv hReady.work0.good gTimer)
  obtain ⟨e,he,hE⟩:=transfer [p,q,r] s post X T 0 0 k 1 1 0 k C timer C timer [] []
    hReady.work0.good gTimer (advance_run X T 0 k C timer [] hReady.work0.good gTimer)
  let G:=step .search (some (code (spec full))) X
  have hZ':iter G (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) z=cfg2 M T (offset [p]) v.inputHead 0 k A timer []:=by
    simpa [G,full,phases,p,q,r,s] using hZ
  have hW':iter G (cfg2 M T (offset [p]) v.inputHead 0 k A timer []) w=
      cfg2 M T (offset [p,q]) v.inputHead 0 k C timer []:=by
    simpa [G,full,phases,p,q,r,s] using hW
  have hA':iter G (cfg2 M T (offset [p,q]) v.inputHead 0 k C timer []) a=
      cfg2 M T (offset [p,q,r]) 0 0 k C timer []:=by
    simpa [G,full,phases,p,q,r,s] using hA
  have hE':iter G (cfg2 M T (offset [p,q,r]) 0 0 k C timer []) e=
      cfg2 M T (offset (phases P d)) 1 0 k C timer []:=by
    simpa [G,full,phases,p,q,r,s] using hE
  refine ⟨z+w+a+e,k,C,?_,?_,hReady,hflen⟩
  · change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at ht
    omega
  · rw [PCMSearchTwin.initial_cfg]
    change iter G (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _=_
    rw [iter_add,iter_add,iter_add,hZ',hW',hA',hE']

/-- Exact view of the same initial physical packing by role-swapping
interpreter. No tape copies or new calls required. -/
theorem ready0 (A:List Nat)(b L ext:Nat)(F:Word)(h:Ready A b L F):
    PCMFiveSector.Packed A b L (H (SourceRecursionShift.startCfg false L ext F))
      (D (SourceRecursionShift.startCfg false L ext F)):=by
  intro i hi
  have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · have e:=h.work0
    change Sector A (PCMFiveSector.offset b L 0) L 0 (fun j=>(zeroTape L).getD j 0)
    refine ⟨e.head,e.room,e.left,e.right,e.flags,?_,e.good⟩
    intro j hj
    rw [e.cells j hj]
    simp [zeroTape,List.getD_eq_getElem?_getD,Nat.lt_succ_of_le hj]
  · have e:=h.work1
    change Sector A (PCMFiveSector.offset b L 1) L 0 (fun j=>(zeroTape L).getD j 0)
    refine ⟨e.head,e.room,e.left,e.right,e.flags,?_,e.good⟩
    intro j hj
    rw [e.cells j hj]
    simp [zeroTape,List.getD_eq_getElem?_getD,Nat.lt_succ_of_le hj]
  · exact h.input
  · exact h.origin
  · have e:=h.output
    change Sector A (PCMFiveSector.offset b L 4) L 0 (fun j=>(inputTape L []).getD j 0)
    refine ⟨e.head,e.room,e.left,e.right,e.flags,?_,e.good⟩
    intro j hj
    rw [e.cells j hj]
    rw [show inputTape L ([]:Word)=zeroTape L by simp [inputTape,zeroTape,List.replicate_succ]]
    simp [zeroTape,List.getD_eq_getElem?_getD,Nat.lt_succ_of_le hj]

#print axioms advance_run
#print axioms initSegment
#print axioms ready0
end ATG.PaperII.SourceRecursionInit
