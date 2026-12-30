import GridCompact2469
import PNP.TM.FramedOutputEquiv
namespace ATG.PaperII.GridExtract2469
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape PNP.Strings
noncomputable section
set_option maxHeartbeats 1500000

theorem return_cursor (w:BitString)(N:Nat)(rest:List Symbol):
 step machine ⟨q (.ret false),fromRight (frame w N) (.mark::rest)⟩=
 ⟨q (.read 0 0),fromRight (frame w N) (.mark::rest)⟩ := by
 simp [step,fromRight,q,trans,action,Tape.read,Tape.write,applyMove]

theorem return_end (w:BitString)(N:Nat):
 step machine ⟨q (.ret true),fromRight (frame w N) [.mark]⟩=
 ⟨q .dropLast,fromLeft (frame w N) [.blank]⟩ :=
 step_left machine _ _ _ _ _ _ (by rw [trans];rfl)

theorem cleanup_run (w:BitString)(N:Nat) :
 steps machine ⟨q .dropLast,fromLeft (frame (w++[true]) N) [.blank]⟩
   (N+1+w.length+3)=
 ⟨.halted .accept,fromRight [.blank,.blank]
   (w.map bitToSymbol++List.replicate (N+2) .blank)⟩ := by
 have hf:written (w++[true])=.one::(w.reverse.map bitToSymbol++anchors):=by simp [written,bitToSymbol]
 have hs:=scan_left machine (pack .dropLast) id (List.replicate N .blank)
   (written (w++[true])) [.blank] (by intro s hs;rw [List.eq_of_mem_replicate hs,trans];rfl)
 have hs':steps machine ⟨q .dropLast,fromLeft (frame (w++[true]) N) [.blank]⟩ N=
     ⟨q .dropLast,fromLeft (.one::(w.reverse.map bitToSymbol++anchors))
       (List.replicate (N+1) .blank)⟩:=by
   simpa [frame,hf,List.reverse_replicate,List.replicate_succ',List.map_id] using hs
 have hd:=step_fromLeft machine (pack .dropLast) .one .blank (q .eraseStart)
   (w.reverse.map bitToSymbol++anchors) (List.replicate (N+1) .blank) (by rw [trans];rfl)
 have hw:=scan_left machine (pack .eraseStart) id (w.reverse.map bitToSymbol)
   anchors (.blank::List.replicate (N+1) .blank) (by
     intro s hs
     obtain ⟨b,_,rfl⟩:=List.mem_map.mp hs
     rw [trans]
     cases b <;>rfl)
 have hw':steps machine ⟨q .eraseStart,fromLeft (w.reverse.map bitToSymbol++anchors) (.blank::List.replicate (N+1) .blank)⟩ w.length =
   ⟨q .eraseStart,fromLeft anchors (w.map bitToSymbol++List.replicate (N+2) .blank)⟩:=by
   simpa [←List.map_reverse,List.replicate_succ,List.map_id] using hw
 have h1:=step_fromLeft machine (pack .eraseStart) .mark .blank (q .eraseOuter)
   [.mark] (w.map bitToSymbol++List.replicate (N+2) .blank) (by rw [trans];rfl)
 have h2:step machine ⟨q .eraseOuter,fromLeft [.mark] (.blank::(w.map bitToSymbol++List.replicate (N+2) .blank))⟩=
     ⟨q .home,fromRight [.blank] (.blank::(w.map bitToSymbol++List.replicate (N+2) .blank))⟩:=by
   simp [step,fromLeft,fromRight,q,trans,action,Tape.read,Tape.write,applyMove,Tape.moveRight]
 have h3:=step_right machine (pack .home) .blank .blank (.halted .accept)
   [.blank] (w.map bitToSymbol++List.replicate (N+2) .blank) (by rw [trans];rfl)
 have hj:=PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain
   (PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain hs' (j:=1) hd) hw') (j:=1) h1) (j:=1) h2) (j:=1) h3
 simpa [anchors,Nat.add_assoc] using hj

theorem cleanup_tape_equiv (w:BitString)(N:Nat):
 TapeEquiv (fromRight [.blank,.blank] (w.map bitToSymbol++List.replicate (N+2) .blank)) (initTape w) := by
 cases w with
 | nil =>
   change TapeEquiv (fromRight [.blank,.blank] (List.replicate (N+2) .blank)) (initTape [])
   rw [show N+2=(N+1)+1 by omega,List.replicate_succ]
   exact ⟨rfl,FramedOutput.blanks_equiv 2,FramedOutput.blanks_equiv (N+1)⟩
 | cons b w =>
   exact ⟨rfl,FramedOutput.blanks_equiv 2,FramedOutput.trailing_blanks_equiv (w.map bitToSymbol) (N+2)⟩

#print axioms cleanup_run
#print axioms cleanup_tape_equiv
end
end ATG.PaperII.GridExtract2469
