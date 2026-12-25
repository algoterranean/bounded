import PaperIITraceScratchPreserve
/-! Actual search-output length and padded output bits from the
append-buffer packed sector (sector 2). Each pass uses native physical
skips and returns to origin; both real tapes and prior output are kept. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.TraceSearchOutput
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMSearchPhase (cfg2)
open PCMNativePhaseList (Phase offset spec)
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open TraceRowHelpers (backPhase)
open TraceSectorMany (phase scanMany bits)
open PCMSearchBuffer (buffer)

def phases (M:Bool):List Phase:=
  List.replicate 2 (PCMPackedDrainList.skipPhase M)++[phase .heads M,backPhase 3 M]++
  List.replicate 2 (PCMPackedDrainList.skipPhase M)++[phase .output M,backPhase 3 M]

theorem outputSegment (pre post:List Phase) (M:Bool) (X:Word)
    (T L h l:Nat) (A B:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat) (out Y:Word)
    (hh:h≤X.length+1) (gB:Good B) (pack:Packed A 0 L H D)
    (hH:H 2=Y.length) (hD:∀ j,D 2 j=(buffer L Y).getD j 0) (hY:Y.length≤L) :
    ∃ t≤24*L+68,
      iter (step .search (some (code (spec (pre++phases M++post)))) X)
        (cfg2 M T (offset pre) h 0 l A B out) t=
      cfg2 M T (offset (pre++phases M)) h 0 l A B
        (out++oneHot (L+1) Y.length++Y++List.replicate (L+1-Y.length) false) := by
  let p:=PCMPackedDrainList.skipPhase M
  let q:=phase .heads M
  let r:=phase .output M
  let b:=backPhase 3 M
  let pre1:=pre++List.replicate 2 p
  let pre2:=pre1++[q]
  let pre3:=pre2++[b]
  let pre4:=pre3++List.replicate 2 p
  let pre5:=pre4++[r]
  let pre6:=pre5++[b]
  let full:=pre++phases M++post
  let o1:=out++oneHot (L+1) Y.length
  let o2:=o1++(Y++List.replicate (L+1-Y.length) false)
  have gA:Good A:=(pack 0 (by decide)).good
  have secs:∀ j<2,∃ h' D',Sector A (sectorOffset 0 L (0+j)) L h' D':=by
    intro j hj;exact ⟨H j,D j,by simpa using pack j (by omega)⟩
  obtain ⟨u,hu,hU⟩:=PCMPackedDrainList.skipMany pre ([q,b]++List.replicate 2 p++[r,b]++post)
      M X T L h l 0 2 A B out hh gA gB secs
  have hHd:bits .heads H D L 2 1=oneHot (L+1) Y.length:=by
    simp [bits,TraceSectorLayout.heads_bits,hH]
  have hOut:bits .output H D L 2 1=Y++List.replicate (L+1-Y.length) false:=by
    simpa [bits,hH,show D 2=(fun j=>(buffer L Y).getD j 0) from funext hD] using TraceSectorLayout.out_bits L Y hY
  obtain ⟨v,hv,hV⟩:=scanMany pre1 (b::(List.replicate 2 p++[r,b]++post)) .heads M X T 0 L h l 2 1 A B H D out hh gB pack (by decide)
  rw [hHd] at hV
  obtain ⟨w,hw,hW⟩:=TraceRowHelpers.backTransfer pre2 (List.replicate 2 p++[r,b]++post) 3 M X T 0 L h l A B H D o1 hh gB pack (by decide)
  obtain ⟨a,ha,hA⟩:=PCMPackedDrainList.skipMany pre3 ([r,b]++post) M X T L h l 0 2 A B o1 hh gA gB secs
  obtain ⟨c,hc,hC⟩:=scanMany pre4 (b::post) .output M X T 0 L h l 2 1 A B H D o1 hh gB pack (by decide)
  rw [hOut] at hC
  obtain ⟨d,hd,hD'⟩:=TraceRowHelpers.backTransfer pre5 post 3 M X T 0 L h l A B H D o2 hh gB pack (by decide)
  let G:=step .search (some (code (spec full))) X
  have hU':iter G (cfg2 M T (offset pre) h 0 l A B out) u=cfg2 M T (offset pre1) h (sectorOffset 0 L 2) l A B out:=by
    simpa [G,full,phases,p,q,r,b,pre1,sectorOffset,List.append_assoc] using hU
  have hV':iter G (cfg2 M T (offset pre1) h (sectorOffset 0 L 2) l A B out) v=cfg2 M T (offset pre2) h (sectorOffset 0 L 3) l A B o1:=by
    simpa [G,full,phases,p,q,r,b,pre1,pre2,o1,TraceSectorMany.phases,List.append_assoc] using hV
  have hW':iter G (cfg2 M T (offset pre2) h (sectorOffset 0 L 3) l A B o1) w=cfg2 M T (offset pre3) h 0 l A B o1:=by
    simpa [G,full,phases,p,q,r,b,pre1,pre2,pre3,List.append_assoc] using hW
  have hA':iter G (cfg2 M T (offset pre3) h 0 l A B o1) a=cfg2 M T (offset pre4) h (sectorOffset 0 L 2) l A B o1:=by
    simpa [G,full,phases,p,q,r,b,pre1,pre2,pre3,pre4,sectorOffset,List.append_assoc] using hA
  have hC':iter G (cfg2 M T (offset pre4) h (sectorOffset 0 L 2) l A B o1) c=cfg2 M T (offset pre5) h (sectorOffset 0 L 3) l A B o2:=by
    simpa [G,full,phases,p,q,r,b,pre1,pre2,pre3,pre4,pre5,o2,TraceSectorMany.phases,List.append_assoc] using hC
  have hD'':iter G (cfg2 M T (offset pre5) h (sectorOffset 0 L 3) l A B o2) d=cfg2 M T (offset pre6) h 0 l A B o2:=by
    simpa [G,full,phases,p,q,r,b,pre1,pre2,pre3,pre4,pre5,pre6,List.append_assoc] using hD'
  refine ⟨u+v+w+a+c+d,?_,?_⟩
  · simp [TraceSectorEmit.stride] at hv hc
    omega
  · change iter G _ _=_
    rw [iter_add,iter_add,iter_add,iter_add,iter_add,hU',hV',hW',hA',hC',hD'']
    simp [pre6,pre5,pre4,pre3,pre2,pre1,phases,p,q,r,b,o1,o2,List.append_assoc]
#print axioms outputSegment
end ATG.PaperII.TraceSearchOutput
