import PaperIIPCMTablesRewind
import PaperIIPCMTablesEncoding
import PaperIIPCMPackedDrainList
/-! A genuine finite native phase segment emits exactly one existing
ConePack frame from the actual packed output and returns its physical
head to the sector's left boundary. Both the header's length and payload
are read from real cells. The arbitrary prior emitted output is preserved. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesFrameFull
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset width spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMCutoff (iter iter_add)
open PCMTablesEncoding (frame)

def headPhase (M:Bool):Phase:=(PCMTablesFrame.spec true,M)
def backPhase (M:Bool):Phase:=(PCMTablesRewind.spec,M)
def dataPhase (M:Bool):Phase:=(PCMTablesFrame.spec false,M)
def phases (M:Bool):List Phase:=
  [headPhase M,backPhase M,PCMPackedDrainList.advancePhase M,dataPhase M,backPhase M]

theorem frameCycle (pre post:List Phase) (M:Bool) (F:Word)
    (T b L h l:Nat) (A B:List Nat) (out prior:Word)
    (hh:h≤F.length+1) (gB:Good B) (ho:out.length≤L)
    (S:Sector A b L out.length (fun j=>(PCMSearchBuffer.buffer L out).getD j 0)) :
    ∃ t≤8*out.length+13,
      iter (step .search (some (code (spec (pre++phases M++post)))) F)
        (cfg2 M T (offset pre) h (cell b 0) l A B prior) t=
      cfg2 M T (offset (pre++phases M)) h b l A B (prior++frame out) := by
  let p:=headPhase M
  let q:=backPhase M
  let r:=PCMPackedDrainList.advancePhase M
  let s:=dataPhase M
  let pre1:=pre++[p]
  let pre2:=pre1++[q]
  let pre3:=pre2++[r]
  let pre4:=pre3++[s]
  let pre5:=pre4++[q]
  let full:=pre++phases M++post
  let hdr:=prior++List.replicate out.length true++[false]
  have hhead:run p.1 F (cfg T 0 h (cell b 0) l A B prior) (2*out.length+1)=
      cfg T p.1.q h (cell b out.length) l A B hdr:=by
    simpa [p,headPhase,hdr,PCMTablesEncoding.frame_map] using
      PCMTablesFrame.emitAll true F T b L h l A B out prior hh gB ho S
  have hback1:run q.1 F (cfg T 0 h (cell b out.length) l A B hdr) (2*out.length+4)=
      cfg T q.1.q h b l A B hdr:=
    PCMTablesRewind.rewind F T b L h l out.length out.length A B _ hdr hh gB S ho
  have hadv:run r.1 F (cfg T 0 h b l A B hdr) 3=
      cfg T r.1.q h (cell b 0) l A B hdr:=by
    simpa [r,PCMPackedDrainList.advancePhase,PCMPackedDrainList.advanceSpec,cell] using
      PCMPackedDrainList.advanceRun F T h b l 3 A B hdr (by decide) hh S.good gB
  have hdata:run s.1 F (cfg T 0 h (cell b 0) l A B hdr) (2*out.length+1)=
      cfg T s.1.q h (cell b out.length) l A B (prior++frame out):=by
    simpa [s,dataPhase,hdr,frame,List.append_assoc] using
      PCMTablesFrame.emitAll false F T b L h l A B out hdr hh gB ho S
  have hback2:run q.1 F (cfg T 0 h (cell b out.length) l A B (prior++frame out)) (2*out.length+4)=
      cfg T q.1.q h b l A B (prior++frame out):=
    PCMTablesRewind.rewind F T b L h l out.length out.length A B _ _ hh gB S ho
  obtain ⟨u,hu,hU⟩:=transfer pre p (q::r::s::q::post) F T h (cell b 0) l (2*out.length+1)
    h (cell b out.length) l A B A B prior hdr S.good gB hhead
  obtain ⟨v,hv,hV⟩:=transfer pre1 q (r::s::q::post) F T h (cell b out.length) l (2*out.length+4)
    h b l A B A B hdr hdr S.good gB hback1
  obtain ⟨w,hw,hW⟩:=transfer pre2 r (s::q::post) F T h b l 3 h (cell b 0) l
    A B A B hdr hdr S.good gB hadv
  obtain ⟨y,hy,hY⟩:=transfer pre3 s (q::post) F T h (cell b 0) l (2*out.length+1)
    h (cell b out.length) l A B A B hdr (prior++frame out) S.good gB hdata
  obtain ⟨z,hz,hZ⟩:=transfer pre4 q post F T h (cell b out.length) l (2*out.length+4)
    h b l A B A B (prior++frame out) (prior++frame out) S.good gB hback2
  let f:=step .search (some (code (spec full))) F
  have hU':iter f (cfg2 M T (offset pre) h (cell b 0) l A B prior) u=
      cfg2 M T (offset pre1) h (cell b out.length) l A B hdr:=by
    simpa [f,full,phases,p,q,r,s,pre1,List.append_assoc] using hU
  have hV':iter f (cfg2 M T (offset pre1) h (cell b out.length) l A B hdr) v=
      cfg2 M T (offset pre2) h b l A B hdr:=by
    simpa [f,full,phases,p,q,r,s,pre1,pre2,List.append_assoc] using hV
  have hW':iter f (cfg2 M T (offset pre2) h b l A B hdr) w=
      cfg2 M T (offset pre3) h (cell b 0) l A B hdr:=by
    simpa [f,full,phases,p,q,r,s,pre1,pre2,pre3,List.append_assoc] using hW
  have hY':iter f (cfg2 M T (offset pre3) h (cell b 0) l A B hdr) y=
      cfg2 M T (offset pre4) h (cell b out.length) l A B (prior++frame out):=by
    simpa [f,full,phases,p,q,r,s,pre1,pre2,pre3,pre4,List.append_assoc] using hY
  have hZ':iter f (cfg2 M T (offset pre4) h (cell b out.length) l A B (prior++frame out)) z=
      cfg2 M T (offset pre5) h b l A B (prior++frame out):=by
    simpa [f,full,phases,p,q,r,s,pre1,pre2,pre3,pre4,pre5,List.append_assoc] using hZ
  refine ⟨u+v+w+y+z,by omega,?_⟩
  change iter f _ _=_
  rw [iter_add,iter_add,iter_add,iter_add,hU',hV',hW',hY',hZ']
  simp [pre5,pre4,pre3,pre2,pre1,phases,p,q,r,s,List.append_assoc]
#print axioms frameCycle
end ATG.PaperII.PCMTablesFrameFull
