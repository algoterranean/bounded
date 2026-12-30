import GridClean2469
import GridConsume2469
namespace ATG.PaperII.GridExtract2469
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape PNP.Strings
open PaperI.ConventionalTrack
open PNP.Intuitionistic.SATArithmetic.BlockMachine
noncomputable section
set_option maxHeartbeats 2500000

theorem grid_extract (cols:List Column)(w:BitString)(hout:outBits cols=w++[true]):
 ∃ k,k≤cols.length*(24*cols.length+40)+13*cols.length+4 ∧ ∃ tape,
   steps machine ⟨.running machine.start,fromRight [.mark,.mark] (gridSymbols cols++[.mark])⟩ k=
     ⟨.halted .accept,tape⟩ ∧ TapeEquiv tape (initTape w) := by
 cases cols with
 | nil=>simp [outBits] at hout
 | cons c cs=>
   obtain ⟨k,N,hk,hN,hr⟩:=consume c cs (flagOf c 0) [] 0
   rw [columnWord_exact] at hr
   have hr':steps machine ⟨.running machine.start,fromRight [.mark,.mark] (gridSymbols (c::cs)++[.mark])⟩ k=
        ⟨q .dropLast,fromLeft (frame (w++[true]) N) [.blank]⟩ := by
      simpa [frame,written,anchors,q,machine,gridSymbols,List.append_assoc,hout] using hr
   have hclean:=cleanup_run w N
   have ht:=PaperI.ConventionalTrack.chain hr' hclean
   refine ⟨k+(N+1+w.length+3),?_,_,ht,cleanup_tape_equiv _ _⟩
   have hlen:=outBits_length (c::cs)
   rw [hout,List.length_append,List.length_singleton] at hlen
   let C:=cs.length+1
   have hK:k≤C*(24*C+40):=by simpa [C] using hk
   have hN':N≤12*C:=by simpa [C] using hN
   have hw:w.length≤C:=by simp [C] at hlen ⊢;omega
   change k+(N+1+w.length+3)≤C*(24*C+40)+13*C+4
   omega
#print axioms grid_extract
end
end ATG.PaperII.GridExtract2469
