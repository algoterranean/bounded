import NativeGeneric2958
import PhysicalGrow2942
namespace A2958
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
open PaperI.ConventionalTrack PaperI.ConventionalInit PaperI.Native A2942
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 2500

/-- Specialization of the actual finite ordinary dynamic caller; its
growth code is the previously checked physical extendGrid TM. -/
def physicalCaller (C:Code) := nativeCaller C extendGrid

theorem physical_resume (C:Code) (s:Fin (C.q+2)) (cols:List Column) (hn:cols≠[])
    (input:Tape) (he:TapeEquiv input (fromRight [.mark,.mark] (gridSymbols cols++[.mark]))) :
    ∃ t,t≤24*cols.length+replaceTime 0+21 ∧ ∃ output,
    steps (physicalCaller C) ⟨.running
      (growIndex (A:=Fintype.card (FullState C.q)) s extendGrid.start),input⟩ t=
      ⟨.running (oldIndex (B:=C.q+2) (readyState C s)),output⟩ ∧
    TapeEquiv output (fromRight [.mark,.mark] (gridSymbols (cols++[blankColumn])++[.mark])) := by
  obtain ⟨k,hk,actual,hr,he'⟩:=extend_grid_run cols hn
  obtain ⟨output,hout,hphys⟩:=run_of_tapeEquiv extendGrid he hr
  obtain ⟨t,ht,hfin⟩:=combine_growth_run (fullMachine C) extendGrid (nativeExit C) (readyState C)
    s input output k hout
  exact ⟨t,by omega,output,hfin,hphys.trans he'⟩

#print axioms physical_resume
end
end A2958
