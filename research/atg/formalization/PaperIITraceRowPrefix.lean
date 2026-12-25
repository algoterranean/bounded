import PaperIITraceRowHelpers
/-! Actual fixed source-state and physical input-head row prefix, from
packed origin back to packed origin, preserving source work and timer.
The finite state header is supplied by the corresponding fixed outer
control region; the input head is restored by a real scratch-boundary
scan. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.TraceRowPrefix
open PaperI.Native PCMSearchTwin
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMVirtualSector (Sector)
open PCMSearchPhase (run cfg2)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open TraceRowHelpers (constPhase inputPhase backPhase)

def phases (q s:Nat) (M:Bool):List Phase:=
  [constPhase (oneHot (q+2) s) M]++List.replicate 5 (PCMPackedDrainList.skipPhase M)++
    [inputPhase M,backPhase 5 M]

theorem prefixSegment (pre post:List Phase) (q s:Nat) (M:Bool) (X:Word)
    (T L h l:Nat) (A B:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat) (out:Word)
    (hh:h≤X.length+1) (gB:Good B) (pack:Packed A 0 L H D)
    (scratch:TraceInputHead.Scratch A (sectorOffset 0 L 5) (X.length+1)) :
    ∃ t≤q+2*X.length+20*L+65,
      iter (step .search (some (code (spec (pre++phases q s M++post)))) X)
        (cfg2 M T (offset pre) h 0 l A B out) t=
      cfg2 M T (offset (pre++phases q s M)) h 0 l A B
        (out++oneHot (q+2) s++oneHot (X.length+2) h) := by
  let p:=constPhase (oneHot (q+2) s) M
  let j:=PCMPackedDrainList.skipPhase M
  let r:=inputPhase M
  let b:=backPhase 5 M
  let pre1:=pre++[p]
  let pre2:=pre1++List.replicate 5 j
  let pre3:=pre2++[r]
  let pre4:=pre3++[b]
  let full:=pre++phases q s M++post
  let o1:=out++oneHot (q+2) s
  let o2:=o1++oneHot (X.length+2) h
  have gA:Good A:=(pack 0 (by decide)).good
  have hp:=TraceRowHelpers.const_run (oneHot (q+2) s) X T h 0 l A B out gA gB hh
  have hlen:(oneHot (q+2) s).length=q+2:=oneHot_length _ _
  rw [hlen] at hp
  obtain ⟨u,hu,hU⟩:=transfer pre p (List.replicate 5 j++[r,b]++post) X T h 0 l (q+3) h 0 l
    A B A B out o1 gA gB hp
  have sec:∀ i<5,∃ h' D',Sector A (sectorOffset 0 L (0+i)) L h' D':=by
    intro i hi;exact ⟨H i,D i,by simpa using pack i hi⟩
  obtain ⟨v,hv,hV⟩:=PCMPackedDrainList.skipMany pre1 ([r,b]++post) M X T L h l 0 5 A B o1 hh gA gB sec
  have hr:=TraceInputHead.emit_head X T h (sectorOffset 0 L 5) l A B o1 scratch gB hh
  obtain ⟨w,hw,hW⟩:=transfer pre2 r (b::post) X T h (sectorOffset 0 L 5) l (2*(X.length+1)+4)
    h (sectorOffset 0 L 5) l A B A B o1 o2 gA gB hr
  obtain ⟨z,hz,hZ⟩:=TraceRowHelpers.backTransfer pre3 post 5 M X T 0 L h l A B H D o2 hh gB pack (by decide)
  let G:=step .search (some (code (spec full))) X
  have hU':iter G (cfg2 M T (offset pre) h 0 l A B out) u=cfg2 M T (offset pre1) h 0 l A B o1:=by
    simpa [G,full,phases,p,j,r,b,pre1,List.append_assoc] using hU
  have hV':iter G (cfg2 M T (offset pre1) h 0 l A B o1) v=
    cfg2 M T (offset pre2) h (sectorOffset 0 L 5) l A B o1:=by
    simpa [G,full,phases,p,j,r,b,pre1,pre2,sectorOffset,List.append_assoc] using hV
  have hW':iter G (cfg2 M T (offset pre2) h (sectorOffset 0 L 5) l A B o1) w=
    cfg2 M T (offset pre3) h (sectorOffset 0 L 5) l A B o2:=by
    simpa [G,full,phases,p,j,r,b,pre1,pre2,pre3,List.append_assoc] using hW
  have hZ':iter G (cfg2 M T (offset pre3) h (sectorOffset 0 L 5) l A B o2) z=
    cfg2 M T (offset pre4) h 0 l A B o2:=by
    simpa [G,full,phases,p,j,r,b,pre1,pre2,pre3,pre4,List.append_assoc] using hZ
  refine ⟨u+v+w+z,by omega,?_⟩
  change iter G _ _=_
  rw [iter_add,iter_add,iter_add,hU',hV',hW',hZ']
  simp [pre4,pre3,pre2,pre1,phases,p,j,r,b,o1,o2,List.append_assoc]
#print axioms prefixSegment
end ATG.PaperII.TraceRowPrefix
