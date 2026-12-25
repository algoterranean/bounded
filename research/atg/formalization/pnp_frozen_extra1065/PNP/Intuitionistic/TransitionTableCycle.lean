import PNP.Intuitionistic.TransitionTableSelection
import PNP.TM.CounterPrefixCleanup

/-! Compose prepared row/symbol/action navigation with the complete selected
transition generator. The core output exposes the promoted index fields;
the final cleanup erases both and restores the original master cursor.
Persistent loop setup remains a frontend/controller obligation. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionTableCycle

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open PreservingRowLookup (Row)

def suffix (row : Row) (trailing : List Row) (s : Symbol) (after : BitString) :=
  TransitionTableSelection.listAfter row trailing s++after

def master (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (s : Symbol) (after : BitString) :=
  TransitionTableSelection.master states start leading row trailing s++after

def inputTape (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  TransitionTableSelection.inputTape states start leading row trailing s action []
    (TransitionSelectedCycle.rest r after word gap capacity right)

def outputTape (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  SegmentScan.fromRight [.mark] ((master states start leading row trailing s after).map bitToSymbol++
    List.replicate gap .blank++ .mark::UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity right)

def machine : TM 10185 := seq TransitionTableSelection.navigation TransitionSelectedCycle.machine

theorem master_eq (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after : BitString)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last) :
    TransitionSelectedCycle.master (TransitionTableSelection.listBefore states start leading row trailing s)
      (TransitionSelectedCycle.values r first last) (suffix row trailing s after) =
      master states start leading row trailing s after := by
  simp only [master,TransitionTableSelection.master_split,TransitionTableSelection.listPrefix_eq,he,
    TransitionSelectedCycle.master,suffix,List.append_assoc]

theorem cursor_eq (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last) :
    TransitionTableSelection.navigationOutput states start leading row trailing s first.length []
      (TransitionSelectedCycle.rest r after word gap capacity right) =
    TransitionSelectedCycle.inputTape r (TransitionTableSelection.listBefore states start leading row trailing s)
      first last (suffix row trailing s after) word gap capacity right := by
  rw [TransitionTableSelection.navigationOutput_eq,he]
  simp only [TransitionSelectedCycle.inputTape,TransitionSelectedCycle.rest,suffix,List.map_append,List.append_assoc]

def runtime (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after : BitString) (gap written : Nat) :=
  TransitionTableSelection.navigationPolynomial.eval (TransitionTableSelection.master states start leading row trailing s).length+
    TransitionSelectedCycle.runtime r (TransitionTableSelection.listBefore states start leading row trailing s)
      first last (suffix row trailing s after) gap written

theorem run_capacity (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last)
    (hw : r.writeSymbol < 4) (hcapacity : TransitionDecodedCycle.space r+1 ≤ capacity) :
    ∃ k, k ≤ runtime r states start leading row trailing s first last after gap word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape r states start leading row trailing s first.length after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      Tape.TapeEquiv actual (outputTape r states start leading row trailing s after (word++TransitionRegisterCycle.bits r)
        (gap+TransitionReusableCycle.freed r+1) (capacity-(TransitionRegisterCycle.bits r).length) right) := by
  obtain ⟨a,ha,ht⟩ := TransitionTableSelection.navigation_run states start leading row trailing s first.length []
    (TransitionSelectedCycle.rest r after word gap capacity right)
    (TransitionTableSelection.master states start leading row trailing s).length (Nat.le_refl _)
  rw [cursor_eq r states start leading row trailing s first last after word gap capacity right he] at ht
  obtain ⟨b,hb,actual,hu,hv⟩ := TransitionSelectedCycle.run_capacity r
    (TransitionTableSelection.listBefore states start leading row trailing s) first last
    (suffix row trailing s after) word gap capacity right hw hcapacity
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionTableSelection.navigation TransitionSelectedCycle.machine _ _ _ a b .accept ht hu
  refine ⟨k,by simp only [runtime]; omega,actual,hr,?_⟩
  simpa only [TransitionSelectedCycle.outputTape,master_eq r states start leading row trailing s first last after he,outputTape] using hv

def polynomial : Polynomial := Polynomial.add TransitionTableSelection.navigationPolynomial TransitionSelectedCycle.polynomial

theorem bounds (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after : BitString) (gap written n : Nat)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last)
    (hn : (fields r).sum+10+(master states start leading row trailing s after).length+gap+written ≤ n) :
    runtime r states start leading row trailing s first last after gap written ≤ polynomial.eval n ∧
      TransitionDecodedCycle.space r ≤ TransitionDecodedCycle.spacePolynomial.eval n := by
  obtain ⟨hr,hs⟩ := TransitionSelectedCycle.bounds r (TransitionTableSelection.listBefore states start leading row trailing s)
    first last (suffix row trailing s after) gap written n (by
      rw [master_eq r states start leading row trailing s first last after he]; exact hn)
  have hm : (TransitionTableSelection.master states start leading row trailing s).length ≤ n := by
    simp only [master,List.length_append] at hn; omega
  have hc := Polynomial.eval_mono TransitionTableSelection.navigationPolynomial hm
  exact ⟨by simp only [runtime,polynomial,Polynomial.eval_add]; omega,hs⟩

/-- An out-of-range action in a valid row stops before the decoder or source
writer. This is an intermediate rejection, not the final accepting fallback. -/
theorem invalid_action (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (rest : List Symbol) (cap : Nat)
    (hi : (TransitionTableSelection.chosen row s).length ≤ action)
    (hcap : (TransitionTableSelection.master states start leading row trailing s).length ≤ cap) :
    ∃ k, k ≤ TransitionTableSelection.polynomial.eval cap ∧ ∃ output,
      steps machine ⟨.running machine.start,TransitionTableSelection.inputTape states start leading row trailing s action [] rest⟩ k =
        ⟨.halted .reject,output⟩ := by
  obtain ⟨a,ha,ht⟩ := TransitionTableSelection.navigation_run states start leading row trailing s action [] rest cap hcap
  rw [TransitionTableSelection.navigationOutput_eq] at ht
  obtain ⟨b,hb,hu⟩ := TransitionSelectedCycle.invalid (TransitionTableSelection.listBefore states start leading row trailing s)
    action (TransitionTableSelection.chosen row s) ((TransitionTableSelection.listAfter row trailing s).map bitToSymbol++rest) cap hi
    (TransitionTableSelection.list_cap states start leading row trailing s cap hcap)
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionTableSelection.navigation TransitionSelectedCycle.machine _ _ _ a b .reject ht hu
  exact ⟨k,by simp only [TransitionTableSelection.polynomial,Polynomial.eval_add]; omega,_,hr⟩

def cleanOutputTape (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  SegmentScan.fromRight [.mark]
    ((TransitionRowNavigation.master states start (TransitionTableSelection.allRows leading row trailing)++after).map bitToSymbol++
      List.replicate gap .blank++ .mark::UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity right)

def cleanMachine : TM 10189 := seq machine CounterPrefixCleanup.machine

def cleanRuntime (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after : BitString) (gap written : Nat) :=
  runtime r states start leading row trailing s first last after gap written+PreservingRowLookup.symbolIndex s+leading.length+4

theorem cleanup_run (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (after word : BitString) (gap capacity : Nat) (right : List Symbol) :
    ∃ output, steps CounterPrefixCleanup.machine
      ⟨.running CounterPrefixCleanup.machine.start,outputTape r states start leading row trailing s after word gap capacity right⟩
        (PreservingRowLookup.symbolIndex s+leading.length+4) = ⟨.halted .accept,output⟩ ∧
      Tape.TapeEquiv output (cleanOutputTape r states start leading row trailing after word gap capacity right) := by
  let R := (TransitionRowNavigation.master states start (TransitionTableSelection.allRows leading row trailing)++after).map bitToSymbol++
    List.replicate gap Symbol.blank++ .mark::UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity right
  have hr := CounterPrefixCleanup.run (PreservingRowLookup.symbolIndex s) leading.length [] R
  refine ⟨_,?_,CounterPrefixCleanup.output_equiv (PreservingRowLookup.symbolIndex s) leading.length R⟩
  simpa only [CounterPrefixCleanup.inputTape,outputTape,master,TransitionTableSelection.master,R,
    List.map_append,List.append_assoc] using hr

/-- All three temporary indices and every decoding/generation workspace are
erased. The original binary master, context bank and output prefix survive,
and the cursor returns to the original master start. -/
theorem clean_run_capacity (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last)
    (hw : r.writeSymbol < 4) (hcapacity : TransitionDecodedCycle.space r+1 ≤ capacity) :
    ∃ k, k ≤ cleanRuntime r states start leading row trailing s first last after gap word.length ∧ ∃ actual,
      steps cleanMachine ⟨.running cleanMachine.start,inputTape r states start leading row trailing s first.length after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      Tape.TapeEquiv actual (cleanOutputTape r states start leading row trailing after (word++TransitionRegisterCycle.bits r)
        (gap+TransitionReusableCycle.freed r+1) (capacity-(TransitionRegisterCycle.bits r).length) right) := by
  obtain ⟨a,ha,middle,ht,hv⟩ := run_capacity r states start leading row trailing s first last after word gap capacity right he hw hcapacity
  obtain ⟨output,hu,heq⟩ := cleanup_run r states start leading row trailing s after (word++TransitionRegisterCycle.bits r)
    (gap+TransitionReusableCycle.freed r+1) (capacity-(TransitionRegisterCycle.bits r).length) right
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv CounterPrefixCleanup.machine hv hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs machine CounterPrefixCleanup.machine _ _ _ a
    (PreservingRowLookup.symbolIndex s+leading.length+4) .accept ht hactual
  exact ⟨k,by simp only [cleanRuntime]; omega,actual,hr,hphysical.trans heq⟩

def cleanPolynomial : Polynomial := Polynomial.add polynomial [4,1]

theorem clean_bounds (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after : BitString) (gap written n : Nat)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last)
    (hn : (fields r).sum+10+(master states start leading row trailing s after).length+gap+written ≤ n) :
    cleanRuntime r states start leading row trailing s first last after gap written ≤ cleanPolynomial.eval n ∧
      TransitionDecodedCycle.space r ≤ TransitionDecodedCycle.spacePolynomial.eval n := by
  obtain ⟨hr,hs⟩ := bounds r states start leading row trailing s first last after gap written n he hn
  have hi : PreservingRowLookup.symbolIndex s+leading.length ≤ n := by
    simp only [master,TransitionTableSelection.master,List.length_append,PrefixCode.encodeNat_length] at hn; omega
  refine ⟨?_,hs⟩
  simp only [cleanRuntime,cleanPolynomial,Polynomial.eval_add]
  change _ ≤ polynomial.eval n+(4+n*(1+n*0))
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionTableCycle
