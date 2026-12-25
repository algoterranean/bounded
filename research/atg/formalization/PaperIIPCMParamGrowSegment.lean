import PaperIIPCMParamReady
/-! Full actual linear growth segment from physical packed origin to
physical packed origin: skip the two work sectors, extend the unary
input by one actual trit, rewind that sector, then rewind both work
sectors. The real output prefix and original timer remain unchanged.
The cyclic linker reuses these fixed native phases. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMParamGrowSegment
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMCompositionPhases (silentCounter)
open PCMCutoff (iter iter_add)
open SourceVirtualReady (Ready)
open SourceVirtualInput (inputTape originTape)
open PCMTablesUnaryGrow (unary)

open PCMTablesGrowFull (packData ready_pack growPhase rewindPhase backPhase phases)

theorem growSegment (pre post:List Phase) (M:Bool) (X V:Word) (T h L l:Nat)
    (A B:List Nat) (prior:Word) (hh:h≤X.length+1) (hi:V.length+1≤L) (gB:Good B)
    (ready:Ready A 0 L V) :
    let C:=A.set (cell (sectorOffset 0 L 2) (V.length+1)) 2
    ∃ t≤8*L+4*V.length+35,
      iter (step .search (some (code (spec (pre++phases M++post)))) X)
        (cfg2 M T (offset pre) h 0 l A B prior) t=
      cfg2 M T (offset (pre++phases M)) h 0 l C B prior ∧ Ready C 0 L (V++[true]) := by
  intro C
  let p:=PCMPackedDrainList.skipPhase M
  let q:=growPhase M
  let r:=rewindPhase M
  let s:=backPhase M
  let pre1:=pre++List.replicate 2 p
  let pre2:=pre1++[q]
  let pre3:=pre2++[r]
  let pre4:=pre3++[s]
  let full:=pre++phases M++post
  have secs:∀ j<2,∃ h' D,Sector A (sectorOffset 0 L (0+j)) L h' D:=by
    intro j hj
    exact ⟨0,packData L V j,by simpa using ready_pack A 0 L V ready j (by omega)⟩
  obtain ⟨t,ht,hskip⟩:=PCMPackedDrainList.skipMany pre (q::r::s::post) M X T L h l 0 2
      A B prior hh ready.work0.good gB secs
  obtain ⟨hg,hr⟩:=PCMParamReady.grow_ready X V T h 0 L A ready hh hi
  have hgrow:=PCMCompositionPhases.oneRun PCMTablesUnaryGrow.spec X T 0 h (sectorOffset 0 L 2) l (2*V.length+6) A B prior ready.work0.good gB
  unfold PCMCompositionPhases.counterRun at hgrow
  rw [hg,PCMCompositionPhases.liftCounter_cfg] at hgrow
  obtain ⟨u,hu,hU⟩:=transfer pre1 q (r::s::post) X T h (sectorOffset 0 L 2) l (2*V.length+6)
    h (cell (sectorOffset 0 L 2) (V.length+1)) l A B C B prior prior ready.work0.good gB hgrow
  have hrew:run r.1 X (cfg T 0 h (cell (sectorOffset 0 L 2) (V.length+1)) l C B prior) (2*(V.length+1)+4)=
      cfg T r.1.q h (sectorOffset 0 L 2) l C B prior:=
    PCMTablesRewind.rewind X T _ L h l (V.length+1) 0 C B _ prior hh gB hr.input hi
  obtain ⟨v,hv,hV⟩:=transfer pre2 r (s::post) X T h (cell (sectorOffset 0 L 2) (V.length+1)) l
    (2*(V.length+1)+4) h (sectorOffset 0 L 2) l C B C B prior prior hr.work0.good gB hrew
  have hback:=PCMTablesBackMany.backAll 2 X T h 0 L C _ _ (ready_pack C 0 L _ hr) (by decide) hh
  have hb:=PCMCompositionPhases.oneRun (PCMTablesBackMany.spec 2) X T 0 h (sectorOffset 0 L 2) l
    (2*(2*L+6)+1) C B prior hr.work0.good gB
  unfold PCMCompositionPhases.counterRun at hb
  rw [hback,PCMCompositionPhases.liftCounter_cfg] at hb
  obtain ⟨w,hw,hW⟩:=transfer pre3 s post X T h (sectorOffset 0 L 2) l (2*(2*L+6)+1)
    h 0 l C B C B prior prior hr.work0.good gB hb
  let G:=step .search (some (code (spec full))) X
  have ht':iter G (cfg2 M T (offset pre) h 0 l A B prior) t=
      cfg2 M T (offset pre1) h (sectorOffset 0 L 2) l A B prior:=by
    simpa [G,full,phases,p,q,r,s,pre1,sectorOffset,List.append_assoc] using hskip
  have hu':iter G (cfg2 M T (offset pre1) h (sectorOffset 0 L 2) l A B prior) u=
      cfg2 M T (offset pre2) h (cell (sectorOffset 0 L 2) (V.length+1)) l C B prior:=by
    simpa [G,full,phases,p,q,r,s,pre1,pre2,List.append_assoc] using hU
  have hv':iter G (cfg2 M T (offset pre2) h (cell (sectorOffset 0 L 2) (V.length+1)) l C B prior) v=
      cfg2 M T (offset pre3) h (sectorOffset 0 L 2) l C B prior:=by
    simpa [G,full,phases,p,q,r,s,pre1,pre2,pre3,List.append_assoc] using hV
  have hw':iter G (cfg2 M T (offset pre3) h (sectorOffset 0 L 2) l C B prior) w=
      cfg2 M T (offset pre4) h 0 l C B prior:=by
    simpa [G,full,phases,p,q,r,s,pre1,pre2,pre3,pre4,List.append_assoc] using hW
  refine ⟨t+u+v+w,by omega,?_,hr⟩
  change iter G _ _=_
  rw [iter_add,iter_add,iter_add,ht',hu',hv',hw']
  simp [pre4,pre3,pre2,pre1,phases,p,q,r,s,List.append_assoc]
#print axioms growSegment
end ATG.PaperII.PCMParamGrowSegment
