import PNP.Intuitionistic.TransitionLoadedCycle
import PNP.TM.RemoteIndexRewind
import PNP.TM.RejectCleanup

/-! Clean the rejecting tape at the end of a selected action list. The
temporary action counter and both promoted fields are erased; the original
master, output, context and persistent action value survive. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionActionCleanup

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan
open PreservingRowLookup (Row)

def rejected (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (rest : List Symbol) :=
  StrictChoiceGuard.layout (TransitionTableSelection.listPrefix states start leading row trailing s)
    (TransitionTableSelection.chosen row s).length (action-(TransitionTableSelection.chosen row s).length) 0 []
    ((StrictChoiceLookup.items (TransitionTableSelection.chosen row s)++TransitionTableSelection.listAfter row trailing s).map bitToSymbol++rest)

theorem invalid_exact (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (rest : List Symbol) (cap : Nat)
    (hi : (TransitionTableSelection.chosen row s).length ≤ action)
    (hcap : (TransitionTableSelection.master states start leading row trailing s).length ≤ cap) :
    ∃ k, k ≤ TransitionTableSelection.polynomial.eval cap ∧
      steps TransitionTableCycle.cleanMachine
        ⟨.running TransitionTableCycle.cleanMachine.start,TransitionTableSelection.inputTape states start leading row trailing s action [] rest⟩ k =
        ⟨.halted .reject,rejected states start leading row trailing s action rest⟩ := by
  obtain ⟨a,ha,ht⟩ := TransitionTableSelection.navigation_run states start leading row trailing s action [] rest cap hcap
  rw [TransitionTableSelection.navigationOutput_eq] at ht
  obtain ⟨b,hb,hu⟩ := TransitionSelectedCycle.invalid (TransitionTableSelection.listBefore states start leading row trailing s)
    action (TransitionTableSelection.chosen row s) ((TransitionTableSelection.listAfter row trailing s).map bitToSymbol++rest) cap hi
    (TransitionTableSelection.list_cap states start leading row trailing s cap hcap)
  obtain ⟨c,hc,hv⟩ := seq_bounded_runs TransitionTableSelection.navigation TransitionSelectedCycle.machine _ _ _ a b .reject ht hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject TransitionTableCycle.machine CounterPrefixCleanup.machine _ _ c hv
  exact ⟨k,by simp only [TransitionTableSelection.polynomial,Polynomial.eval_add]; omega,by
    simpa only [rejected,TransitionTableSelection.listPrefix_eq,List.map_append,List.append_assoc] using hr⟩

def cleanup : TM 8 := seq RemoteIndexRewind.machine CounterPrefixCleanup.machine
def cleanupRuntime (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (s : Symbol) (action : Nat) :=
  2*(TransitionTableSelection.master states start leading row trailing s).length+2*action+8

theorem cleanup_run (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (rest : List Symbol)
    (hi : (TransitionTableSelection.chosen row s).length ≤ action) :
    ∃ k, k ≤ cleanupRuntime states start leading row trailing s action ∧ ∃ actual,
      steps cleanup ⟨.running cleanup.start,rejected states start leading row trailing s action rest⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (fromRight [.mark] ((TransitionRowNavigation.master states start (TransitionTableSelection.allRows leading row trailing)).map bitToSymbol++rest)) := by
  let values := TransitionTableSelection.chosen row s
  let P := TransitionTableSelection.listPrefix states start leading row trailing s++List.replicate values.length true
  let R := (StrictChoiceLookup.items values++TransitionTableSelection.listAfter row trailing s).map bitToSymbol++rest
  have hc : values.length+(action-values.length)=action := by dsimp only [values]; omega
  have h0 := RemoteIndexRewind.counter_run P values.length (action-values.length) false [] R
  rw [hc] at h0
  have hsource : P.map bitToSymbol++Symbol.zero::R =
      (TransitionTableSelection.master states start leading row trailing s).map bitToSymbol++rest := by
    rw [TransitionTableSelection.master_split]
    simp only [P,R,values,StrictChoiceLookup.list_eq,PrefixCode.encodeNat,List.map_append,List.map_replicate,
      List.map_cons,bitToSymbol,List.append_assoc,List.cons_append,List.nil_append,StrictChoiceLookup.items]
  have heq := RemoteIndexRewind.output_equiv P action (Symbol.zero::R)
  rw [hsource] at heq
  let S := (TransitionRowNavigation.master states start (TransitionTableSelection.allRows leading row trailing)).map bitToSymbol++rest
  have h1 := CounterPrefixCleanup.run (PreservingRowLookup.symbolIndex s) leading.length [] S
  have hinput : CounterPrefixCleanup.inputTape (PreservingRowLookup.symbolIndex s) leading.length [] S =
      fromRight [.mark] ((TransitionTableSelection.master states start leading row trailing s).map bitToSymbol++rest) := by
    simp only [CounterPrefixCleanup.inputTape,TransitionTableSelection.master,S,List.map_append,List.append_assoc]
  rw [hinput] at h1
  obtain ⟨actual,hactual,hactualEq⟩ := run_of_tapeEquiv CounterPrefixCleanup.machine heq h1
  have h0' : steps RemoteIndexRewind.machine ⟨.running RemoteIndexRewind.machine.start,
      rejected states start leading row trailing s action rest⟩ (P.length+2*action+4) =
      ⟨.halted .accept,RemoteIndexRewind.outputTape P action [] (Symbol.zero::R)⟩ := by
    simpa only [rejected,StrictChoiceGuard.layout,P,R,values,List.replicate_zero,List.nil_append,bitToSymbol] using h0
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs RemoteIndexRewind.machine CounterPrefixCleanup.machine _ _ _
    (P.length+2*action+4) (PreservingRowLookup.symbolIndex s+leading.length+4) .accept h0' hactual
  have hlen : P.length ≤ (TransitionTableSelection.master states start leading row trailing s).length := by
    rw [TransitionTableSelection.master_split]
    simp only [P,values,List.length_append,List.length_replicate,StrictChoiceLookup.list_length]; omega
  have hindex : PreservingRowLookup.symbolIndex s+leading.length ≤
      (TransitionTableSelection.master states start leading row trailing s).length := by
    simp only [TransitionTableSelection.master,List.length_append,PrefixCode.encodeNat_length]; omega
  exact ⟨k,by simp only [cleanupRuntime]; omega,actual,hr,
    hactualEq.trans (CounterPrefixCleanup.output_equiv (PreservingRowLookup.symbolIndex s) leading.length S)⟩

def suffix (r : Registers) (after word : BitString) (gap capacity action : Nat) (right : List Symbol) :=
  after.map bitToSymbol++List.replicate gap Symbol.blank++ .mark::UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity
    (TransitionIndexSetup.persistent action right)

theorem cursor_eq (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hq : r.oldState=leading.length) (hs : r.readSymbol=PreservingRowLookup.symbolIndex s) :
    TransitionIndexSetup.outputTape r (TransitionLoadedCycle.rawMaster states start leading row trailing after) word gap capacity action right =
      TransitionTableSelection.inputTape states start leading row trailing s action [] (suffix r after word gap capacity action right) := by
  simp only [TransitionIndexSetup.outputTape,TransitionIndexSetup.source,TransitionIndexSetup.span,
    TransitionTableSelection.inputTape,TransitionRowNavigation.inputTape,TransitionLoadedCycle.rawMaster,suffix,hq,hs,
    List.map_append,List.append_assoc]

def machine : TM 10534 := RejectCleanup.machine TransitionLoadedCycle.machine cleanup
def invalidRuntime (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (after word : BitString) (gap capacity : Nat) :=
  TransitionIndexSetup.runtime r (TransitionLoadedCycle.rawMaster states start leading row trailing after) word gap capacity action+
    TransitionTableSelection.polynomial.eval (TransitionTableSelection.master states start leading row trailing s).length+
    cleanupRuntime states start leading row trailing s action

theorem invalid (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hq : r.oldState=leading.length) (hs : r.readSymbol=PreservingRowLookup.symbolIndex s)
    (hi : (TransitionTableSelection.chosen row s).length ≤ action) :
    ∃ k, k ≤ invalidRuntime r states start leading row trailing s action after word gap capacity ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        TransitionIndexSetup.inputTape r (TransitionLoadedCycle.rawMaster states start leading row trailing after) word gap capacity action right⟩ k =
        ⟨.halted .reject,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape r (TransitionLoadedCycle.rawMaster states start leading row trailing after) word gap capacity action right) := by
  obtain ⟨a,ha,middle,ht,hphysical⟩ := TransitionIndexSetup.run r
    (TransitionLoadedCycle.rawMaster states start leading row trailing after) word gap capacity action right
  rw [cursor_eq r states start leading row trailing s action after word gap capacity right hq hs] at hphysical
  obtain ⟨b,hb,hu⟩ := invalid_exact states start leading row trailing s action (suffix r after word gap capacity action right)
    (TransitionTableSelection.master states start leading row trailing s).length hi (by omega)
  obtain ⟨out,hout,houtEq⟩ := run_of_tapeEquiv TransitionTableCycle.cleanMachine hphysical hu
  obtain ⟨c,hc,hv⟩ := seq_bounded_runs TransitionIndexSetup.machine TransitionTableCycle.cleanMachine _ _ _ a b .reject ht hout
  obtain ⟨d,hd,clean,hclean,hcleanEq⟩ := cleanup_run states start leading row trailing s action (suffix r after word gap capacity action right) hi
  obtain ⟨actual,hactual,hactualEq⟩ := run_of_tapeEquiv cleanup houtEq hclean
  obtain ⟨k,hk,hr⟩ := RejectCleanup.reject TransitionLoadedCycle.machine cleanup _ _ _ c d hv hactual
  refine ⟨k,by simp only [invalidRuntime]; omega,actual,hr,?_⟩
  have he := hactualEq.trans hcleanEq
  simpa only [TransitionIndexSetup.inputTape,TransitionIndexSetup.source,TransitionIndexSetup.span,
    TransitionLoadedCycle.rawMaster,suffix,List.map_append,List.append_assoc] using he

end PNP.Intuitionistic.SATArithmetic.TransitionActionCleanup
