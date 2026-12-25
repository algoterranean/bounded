import PaperIConventionalInitHome

/-! Actual composition of the four checked physical initialization
passes: origin, origin-column replacement, full mixed raw/mark expansion,
and rewind home. The input is the repository's real budget tape, and the
output is exactly the initial prepared native configuration up to
whole-tape equivalence. No hidden resetting of the tape. -/
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape PNP.Strings PNP.Complexity
open PaperI.ConventionalTrack
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def TapeRun (M:TM n) (input output:Tape) (budget:Nat) : Prop :=
  ∃ k,k≤budget ∧ ∃ actual,steps M ⟨.running M.start,input⟩ k=⟨.halted .accept,actual⟩ ∧
    TapeEquiv actual output

theorem TapeRun.seq {M:TM n} {D:TM m} {input mid output:Tape} {a b:Nat}
    (hM:TapeRun M input mid a) (hD:TapeRun D mid output b) :
    TapeRun (PNP.TM.seq M D) input output (a+b) := by
  obtain ⟨u,hu,t,ht,hEq⟩:=hM
  obtain ⟨v,hv,w,hw,hEq'⟩:=hD
  obtain ⟨actual,hactual,hphysical⟩:=run_of_tapeEquiv D hEq hw
  obtain ⟨k,hk,hr⟩:=seq_bounded_runs M D _ _ _ u v .accept ht hactual
  exact ⟨k,by omega,actual,hr,hphysical.trans hEq'⟩

def originPass := seq prelude (replaceCell originColumn)
def expansionPass := seq originPass expandLoop
def initializer := seq expansionPass home

def initializerTime (n b:Nat) : Nat :=
  (n+5)+replaceTime (n+b)+((n+b)*(replaceTime (n+b)+1)+1)+(12*(n+b+1)+6)

theorem initializer_run (F:BitString) (C:PaperI.Native.Code) (T n:Nat) :
    TapeRun initializer (budgetTapeFor (n+1) F)
      (preparedTape F (PaperI.Native.initial .decision (some C) T) (F.length+(n+1)) [] [])
      (initializerTime F.length (n+1)) := by
  let b:=n+1
  let R:=rawTail F b
  let preTape:=fromRight [.mark,.mark] (.mark::(R++[.blank]))
  let originTape:=fromRight ((columnSymbols originColumn).reverse++[.mark,.mark]) (R++[.blank])
  let expandedTape:=fromRight ((gridSymbols (initialColumns F b)).reverse++[.mark,.mark]) [.mark]
  have hn:nonblank R:=rawTail_nonblank F b
  have hl:R.length=F.length+b:=rawTail_length F b
  have hpre:TapeRun prelude (budgetTapeFor b F) preTape (F.length+5):=by
    obtain ⟨actual,hr,he⟩:=run_of_tapeEquiv prelude (budgetTape_tail_equiv F n) (prelude_run F n)
    exact ⟨_,le_rfl,actual,hr,he⟩
  have horigin:TapeRun (replaceCell originColumn) preTape originTape (replaceTime (F.length+b)):=by
    have hr:=replace_run (columnSymbols originColumn) (column_length _) .mark R [.mark,.mark] hn
    rw [hl] at hr
    exact hr
  have hexpand:TapeRun expandLoop originTape expandedTape ((F.length+b)*(replaceTime (F.length+b)+1)+1):=by
    obtain ⟨k,hk,actual,hr,he⟩:=expand_complete R ((columnSymbols originColumn).reverse++[.mark,.mark]) hn
    refine ⟨k,by rwa [hl] at hk,actual,hr,?_⟩
    simpa [expandedTape,initialColumns,R,gridSymbols,List.reverse_append,List.append_assoc] using he
  have hhome:TapeRun home expandedTape
      (preparedTape F (PaperI.Native.initial .decision (some C) T) (F.length+b) [] []) (12*(F.length+b+1)+6):=by
    obtain ⟨k,hk,hr⟩:=home_run (initialColumns F b) originColumn (R.map sourceColumn) rfl
    have hgrid:=initial_grid_eq F C T b
    refine ⟨k,by rwa [initial_columns_length] at hk,_,hr,?_⟩
    rw [hgrid]
    exact TapeEquiv.refl _
  exact ((hpre.seq horigin).seq hexpand).seq hhome

#print axioms TapeRun.seq
#print axioms initializer_run
end
end PaperI.ConventionalInit
