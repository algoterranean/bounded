import PaperIITraceRowPrefix
/-! Actual complete work-head and work-cell field segment. Scans the
first n packed source work sectors twice (one-hot heads first, two-bit
trit arrays second), returns physical head to origin after each pass,
preserves every source/timer cell and arbitrary previous row bits. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.TraceWorkFields
open PaperI.Native PCMSearchTwin
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMSearchPhase (cfg2)
open PCMNativePhaseList (Phase offset spec)
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open TraceRowHelpers (backPhase)
open TraceSectorEmit (Mode)
open TraceSectorMany (bits)

def phases (n:Nat) (M:Bool):List Phase:=
  TraceSectorMany.phases .heads M n++[backPhase n M]++
  TraceSectorMany.phases .cells M n++[backPhase n M]

theorem workSegment (pre post:List Phase) (n:Nat) (M:Bool) (X:Word)
    (T L h l:Nat) (A B:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat) (out:Word)
    (hh:h≤X.length+1) (gB:Good B) (pack:Packed A 0 L H D) (hn:n≤5) :
    ∃ t≤n*(3+(L+1)*2)+n*(3+(L+1)*3)+2*(n*(2*L+6)+1),
      iter (step .search (some (code (spec (pre++phases n M++post)))) X)
        (cfg2 M T (offset pre) h 0 l A B out) t=
      cfg2 M T (offset (pre++phases n M)) h 0 l A B
        (out++bits .heads H D L 0 n++bits .cells H D L 0 n) := by
  let p:=TraceSectorMany.phases .heads M n
  let r:=TraceSectorMany.phases .cells M n
  let b:=backPhase n M
  let pre1:=pre++p
  let pre2:=pre1++[b]
  let pre3:=pre2++r
  let pre4:=pre3++[b]
  let full:=pre++phases n M++post
  let o1:=out++bits .heads H D L 0 n
  let o2:=o1++bits .cells H D L 0 n
  obtain ⟨u,hu,hU⟩:=TraceSectorMany.scanMany pre ([b]++r++[b]++post) .heads M X T 0 L h l 0 n A B H D out hh gB pack (by omega)
  obtain ⟨v,hv,hV⟩:=TraceRowHelpers.backTransfer pre1 (r++[b]++post) n M X T 0 L h l A B H D o1 hh gB pack hn
  obtain ⟨w,hw,hW⟩:=TraceSectorMany.scanMany pre2 (b::post) .cells M X T 0 L h l 0 n A B H D o1 hh gB pack (by omega)
  obtain ⟨z,hz,hZ⟩:=TraceRowHelpers.backTransfer pre3 post n M X T 0 L h l A B H D o2 hh gB pack hn
  let G:=step .search (some (code (spec full))) X
  have hU':iter G (cfg2 M T (offset pre) h 0 l A B out) u=
      cfg2 M T (offset pre1) h (sectorOffset 0 L n) l A B o1:=by
    simpa [G,full,phases,p,r,b,pre1,sectorOffset,o1,List.append_assoc] using hU
  have hV':iter G (cfg2 M T (offset pre1) h (sectorOffset 0 L n) l A B o1) v=
      cfg2 M T (offset pre2) h 0 l A B o1:=by
    simpa [G,full,phases,p,r,b,pre1,pre2,List.append_assoc] using hV
  have hW':iter G (cfg2 M T (offset pre2) h 0 l A B o1) w=
      cfg2 M T (offset pre3) h (sectorOffset 0 L n) l A B o2:=by
    simpa [G,full,phases,p,r,b,pre1,pre2,pre3,sectorOffset,o2,List.append_assoc] using hW
  have hZ':iter G (cfg2 M T (offset pre3) h (sectorOffset 0 L n) l A B o2) z=
      cfg2 M T (offset pre4) h 0 l A B o2:=by
    simpa [G,full,phases,p,r,b,pre1,pre2,pre3,pre4,List.append_assoc] using hZ
  refine ⟨u+v+w+z,?_,?_⟩
  · simp only [TraceSectorEmit.stride] at hu hw
    omega
  · change iter G _ _=_
    rw [iter_add,iter_add,iter_add,hU',hV',hW',hZ']
    simp [pre4,pre3,pre2,pre1,phases,p,r,b,o1,o2,List.append_assoc]
#print axioms workSegment
end ATG.PaperII.TraceWorkFields
