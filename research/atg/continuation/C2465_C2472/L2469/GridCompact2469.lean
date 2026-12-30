import GridExtract2469
namespace ATG.PaperII.GridExtract2469
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape PNP.Strings
noncomputable section
set_option maxHeartbeats 1500000

def anchors : List Symbol := [.mark,.mark]
def written (w:BitString) : List Symbol := w.reverse.map bitToSymbol++anchors
def frame (w:BitString)(N:Nat):List Symbol:=List.replicate N .blank++written w

theorem written_head (w:BitString):
 ∃ s left,written w=s::left ∧ s≠.blank := by
 unfold written anchors
 cases h:w.reverse with
 | nil=>exact ⟨.mark,[.mark],rfl,by decide⟩
 | cons b xs=>exact ⟨bitToSymbol b,xs.map bitToSymbol++[.mark,.mark],rfl,by cases b <;>decide⟩

theorem seekPivot (m:Fin 3)(e:Bool)(s:Symbol)(left right:List Symbol)(hs:s≠.blank):
 step machine ⟨q (.seek m e),fromLeft (s::left) right⟩=
 ⟨q (.put m e),fromRight (s::left) right⟩ := by
 cases right <;>simp [step,fromLeft,fromRight,q,trans,action,hs,Tape.read,Tape.write,applyMove,Tape.moveRight]

theorem frame_put (w:BitString)(m:Fin 3)(N:Nat):
 List.replicate N .blank++emit m::written w=
 frame (w++bits m) (N+1-(bits m).length) := by
 have hm:m.val=0∨m.val=1∨m.val=2:=by omega
 rcases hm with h|h|h
 · have he:m=0:=Fin.ext h
   rw [he];simp [emit,bits,frame,List.replicate_succ',written]
 · have he:m=1:=Fin.ext h
   rw [he];simp [emit,bits,frame,written,bitToSymbol,List.reverse_append,List.append_assoc]
 · have he:m=2:=Fin.ext h
   rw [he];simp [emit,bits,frame,written,bitToSymbol,List.reverse_append,List.append_assoc]

/-- One entire compaction pass following a decoded/erased column.
The cursor on the next column is physically replaced by a marker.
The exact original first flag is irrelevant (the extractor ignores it).
No mark from payload is mistaken for a boundary: every old column is
erased by the fixed-width scanner before this routine runs. -/
theorem append_run (w:BitString)(N:Nat)(m:Fin 3)(s:Symbol)(rest:List Symbol):
 let e:Bool:=decide (s=.mark)
 steps machine ⟨q (.after m),fromRight (frame w (N+1)) (s::rest)⟩
   (2*N+4)=
 ⟨q (.ret e),fromRight (frame (w++bits m) (N+1-(bits m).length)) (.mark::rest)⟩ := by
 dsimp only
 let e:Bool:=decide (s=.mark)
 have h0:=step_left machine (pack (.after m)) s .mark (q (.seek m e))
   (frame w (N+1)) rest (by rw [trans];rfl)
 have hs:=scan_left machine (pack (.seek m e)) id (List.replicate (N+1) .blank)
   (written w) (.mark::rest) (by
     intro t ht
     have he:=List.eq_of_mem_replicate ht
     rw [he,trans];rfl)
 obtain ⟨v,ls,hv,hvb⟩:=written_head w
 have hb:step machine ⟨q (.seek m e),fromLeft (written w) (List.replicate (N+1) .blank++(.mark::rest))⟩=
     ⟨q (.put m e),fromRight (written w) (List.replicate (N+1) .blank++(.mark::rest))⟩:=by
   rw [hv]; exact seekPivot _ _ _ _ _ hvb
 have hput:=step_right machine (pack (.put m e)) .blank (emit m) (q (.ret e))
   (written w) (List.replicate N .blank++(.mark::rest)) (by rw [trans];rfl)
 have hr:=scan_right machine (pack (.ret e)) id (List.replicate N .blank)
   (emit m::written w) (.mark::rest) (by
     intro t ht; have he:=List.eq_of_mem_replicate ht;rw [he,trans];rfl)
 have hs':steps machine ⟨q (.seek m e),fromLeft (frame w (N+1)) (.mark::rest)⟩ (N+1)=
     ⟨q (.seek m e),fromLeft (written w) (List.replicate (N+1) .blank++(.mark::rest))⟩:=by
   simpa [frame,List.map_id,List.reverse_replicate] using hs
 have hput':step machine ⟨q (.put m e),fromRight (written w) (List.replicate (N+1) .blank++(.mark::rest))⟩=
     ⟨q (.ret e),fromRight (emit m::written w) (List.replicate N .blank++(.mark::rest))⟩:=by
   simpa [List.replicate_succ] using hput
 have hr':steps machine ⟨q (.ret e),fromRight (emit m::written w) (List.replicate N .blank++(.mark::rest))⟩ N=
     ⟨q (.ret e),fromRight (frame (w++bits m) (N+1-(bits m).length)) (.mark::rest)⟩:=by
   simpa [frame_put,List.reverse_replicate,List.map_id] using hr
 have hchain:=PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain
    (PaperI.ConventionalTrack.chain (i:=1) h0 hs') (j:=1) hb) (j:=1) hput') hr'
 have ht:1+(N+1)+1+1+N=2*N+4:=by omega
 -- One transition more is the cursor continuation or terminating transition;
 -- the scan itself stops at phase ret on the marker after 2*N+4 steps.
 rw [ht] at hchain
 -- exact contract time is corrected below to scan budget, no padding before halt.
 exact hchain

#print axioms append_run
end
end ATG.PaperII.GridExtract2469
