import PaperIITraceSectorMany
/-! Native row emit helpers: fixed finite source-state header, and
genuine physical sector return with arbitrary prior emitted bits. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.TraceRowHelpers
open PaperI.Native PCMSearchTwin
open PCMVirtualSector (Sector)
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMSearchPhase (run cfg2)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter)
open PCMSearchBuffer (digit)

def constSpec (w:Word):Spec where
  q:=w.length+1
  action s _ a b:=⟨s+1,1,a,1,b,1,if s<w.length then digit (w.getD s false) else 0⟩
  pos:=by omega
  legal:=by
    intro s a x y hs ha hx hy
    simp [hx,hy]
    refine ⟨by omega,?_⟩
    split
    · simp [digit];split <;> decide
    · decide

theorem const_prefix (w X:Word) (T h k l n:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hh:h≤X.length+1) (hn:n≤w.length) :
    run (constSpec w) X (cfg T 0 h k l A B out) n=
      cfg T n h k l A B (out++w.take n) := by
  induction n with
  | zero=>simp [run,iter]
  | succ n ih=>
    change step .search (some (code (constSpec w))) X (run (constSpec w) X (cfg T 0 h k l A B out) n)=_
    rw [ih (by omega),step_live _ _ _ _ _ _ _ _ _ _ (by change n<w.length+1;omega)
      (read_good _ _ gA) (read_good _ _ gB)]
    have hn':n<w.length:=by omega
    have hbit:w.getD n false=w[n]:=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn']
    have hI:moveInput X.length h 1=h:=by simp [moveInput,moveHead,hh]
    simp only [constSpec,hn',if_true,hI,moveHead,Nat.add_sub_cancel,PCMRight.set_same]
    rw [hbit,List.take_succ_eq_append_getElem hn']
    cases he:w[n] <;> simp [digit,appendAction,he,List.append_assoc]

theorem const_run (w X:Word) (T h k l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hh:h≤X.length+1) :
    run (constSpec w) X (cfg T 0 h k l A B out) (w.length+1)=
      cfg T (constSpec w).q h k l A B (out++w) := by
  change step .search (some (code (constSpec w))) X (run (constSpec w) X (cfg T 0 h k l A B out) w.length)=_
  rw [const_prefix _ _ _ _ _ _ _ _ _ _ gA gB hh (by omega),List.take_length,
    step_live _ _ _ _ _ _ _ _ _ _ (by change w.length<w.length+1;omega) (read_good _ _ gA) (read_good _ _ gB)]
  simp [constSpec,moveInput,moveHead,hh,appendAction]

def constPhase (w:Word) (M:Bool):Phase:=(constSpec w,M)
def inputPhase (M:Bool):Phase:=(TraceInputHead.spec,M)
def backPhase (n:Nat) (M:Bool):Phase:=(PCMCompositionPhases.silentCounter (PCMTablesBackMany.spec n),M)

theorem backTransfer (pre post:List Phase) (n:Nat) (M:Bool) (X:Word)
    (T b L h l:Nat) (A B:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat) (out:Word)
    (hh:h≤X.length+1) (gB:Good B) (pack:Packed A b L H D) (hn:n≤5) :
    ∃ t≤n*(2*L+6)+1,
      iter (step .search (some (code (spec (pre++backPhase n M::post)))) X)
        (cfg2 M T (offset pre) h (sectorOffset b L n) l A B out) t=
      cfg2 M T (offset (pre++[backPhase n M])) h b l A B out := by
  let p:=backPhase n M
  have hr:=PCMTablesBackMany.backAll n X T h b L A H D pack hn hh
  have hRun:=PCMCompositionPhases.oneRun (PCMTablesBackMany.spec n) X T 0 h (sectorOffset b L n) l
    (n*(2*L+6)+1) A B out (pack 0 (by decide)).good gB
  unfold PCMCompositionPhases.counterRun at hRun
  rw [hr,PCMCompositionPhases.liftCounter_cfg] at hRun
  exact transfer pre p post X T h (sectorOffset b L n) l (n*(2*L+6)+1) h b l A B A B out out
    (pack 0 (by decide)).good gB hRun
#print axioms const_prefix
#print axioms const_run
#print axioms backTransfer
end ATG.PaperII.TraceRowHelpers
