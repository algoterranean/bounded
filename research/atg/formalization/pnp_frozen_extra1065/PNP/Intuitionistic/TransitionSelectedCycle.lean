import PNP.TM.StrictChoiceLookup
import PNP.Intuitionistic.TransitionReusableCycle
import PNP.Complexity.UniversalBoundedNP

/-! Select within one actual counted transition list, erase the temporary
exterior index, generate that transition's source term, and return to the
preserved master. Preparing the index/context and finding this list header
are not part of this machine. Out-of-range selection rejects before generation. -/

namespace PNP.Intuitionistic.SATArithmetic.TransitionSelectedCycle

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity TransitionPositionSource

def values (r : Registers) (leading trailing : List Nat) := leading ++ TransitionDecodedCycle.code r :: trailing
def selectedBefore (r : Registers) (before : BitString) (leading trailing : List Nat) :=
  StrictChoiceLookup.selectedPrefix before (values r leading trailing).length leading
def selectedAfter (trailing : List Nat) (suffix : BitString) := StrictChoiceLookup.items trailing ++ suffix
def master (before : BitString) (list : List Nat) (suffix : BitString) :=
  before ++ [false] ++ PrefixCode.nat.list.encode list ++ suffix

theorem master_eq (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix : BitString) :
    TransitionDecodedCycle.master r (selectedBefore r before leading trailing) (selectedAfter trailing suffix) =
      master before (values r leading trailing) suffix := by
  simp only [TransitionDecodedCycle.master,TransitionMetadata.master,selectedBefore,selectedAfter,
    StrictChoiceLookup.selectedPrefix,StrictChoiceLookup.headerPrefix,master,StrictChoiceLookup.list_eq,
    values,StrictChoiceLookup.items_append,StrictChoiceLookup.items_cons,PrefixCode.encodeNat,List.append_assoc,
    List.cons_append,List.nil_append]

def rest (r : Registers) (suffix word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  suffix.map bitToSymbol ++ List.replicate (TransitionMetadata.space (TransitionMetadata.residue (TransitionDecodedCycle.code r))+gap+1) .blank ++
    .mark :: UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity right
def inputTape (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix word : BitString)
    (gap capacity : Nat) (right : List Symbol) :=
  StrictChoiceLookup.inputTape before leading.length (values r leading trailing) [] (rest r suffix word gap capacity right)
def outputTape (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix word : BitString)
    (gap capacity : Nat) (right : List Symbol) :=
  SegmentScan.fromRight [.mark]
    ((master before (values r leading trailing) suffix).map bitToSymbol ++ List.replicate gap .blank ++
      .mark :: UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity right)

def machine : TM 10081 := seq StrictChoiceLookup.withoutIndex TransitionReusableCycle.machine
def runtime (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix : BitString) (gap written : Nat) :=
  StrictChoiceLookup.withoutIndexPolynomial.eval (master before (values r leading trailing) suffix).length +
  TransitionReusableCycle.runtime r (selectedBefore r before leading trailing) (selectedAfter trailing suffix) gap written

theorem cursor_eq (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix word : BitString)
    (gap capacity : Nat) (right : List Symbol) :
    RetainedStart.copyTape (selectedBefore r before leading trailing) 0
      ((StrictChoiceLookup.items (TransitionDecodedCycle.code r :: trailing)).map bitToSymbol ++ rest r suffix word gap capacity right) =
      TransitionDecodedCycle.inputTape r (selectedBefore r before leading trailing) (selectedAfter trailing suffix) word gap capacity right := by
  simp only [TransitionDecodedCycle.inputTape,TransitionMetadata.inputTape,StrictChoiceLookup.items_cons,
    selectedAfter,rest,PrefixCode.encodeNat,List.map_append,List.map_replicate,List.map_cons,
    bitToSymbol,List.append_assoc,List.cons_append,List.nil_append]

theorem output_eq (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix word : BitString)
    (gap capacity : Nat) (right : List Symbol) :
    TransitionReusableCycle.masterTape r (selectedBefore r before leading trailing) (selectedAfter trailing suffix) word gap capacity right =
      outputTape r before leading trailing suffix word gap capacity right := by
  simp only [TransitionReusableCycle.masterTape,master_eq,outputTape]

theorem run_capacity (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix word : BitString)
    (gap capacity : Nat) (right : List Symbol) (hw : r.writeSymbol < 4)
    (hcapacity : TransitionDecodedCycle.space r+1 ≤ capacity) :
    ∃ k, k ≤ runtime r before leading trailing suffix gap word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape r before leading trailing suffix word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (outputTape r before leading trailing suffix (word ++ TransitionRegisterCycle.bits r)
        (gap+TransitionReusableCycle.freed r+1) (capacity-(TransitionRegisterCycle.bits r).length) right) := by
  have hcap : before.length+1+(PrefixCode.nat.list.encode (values r leading trailing)).length ≤
      (master before (values r leading trailing) suffix).length := by
    simp only [master,List.length_append,List.length_cons,List.length_nil]; omega
  obtain ⟨a,ha,selected,ht,he⟩ := StrictChoiceLookup.withoutIndex_valid before leading (TransitionDecodedCycle.code r) trailing
    (rest r suffix word gap capacity right) (master before (values r leading trailing) suffix).length hcap
  change TapeEquiv selected (RetainedStart.copyTape (selectedBefore r before leading trailing) 0
    ((StrictChoiceLookup.items (TransitionDecodedCycle.code r :: trailing)).map bitToSymbol ++ rest r suffix word gap capacity right)) at he
  rw [cursor_eq] at he
  obtain ⟨b,hb,canonical,hu,hf⟩ := TransitionReusableCycle.run_capacity r
    (selectedBefore r before leading trailing) (selectedAfter trailing suffix) word gap capacity right hw hcapacity
  obtain ⟨actual,hv,hg⟩ := run_of_tapeEquiv TransitionReusableCycle.machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs StrictChoiceLookup.withoutIndex TransitionReusableCycle.machine _ _ _ a b .accept ht hv
  rw [output_eq] at hf
  exact ⟨k,by simp only [runtime]; omega,actual,hr,hg.trans hf⟩

def polynomial : Polynomial := Polynomial.add StrictChoiceLookup.withoutIndexPolynomial TransitionReusableCycle.polynomial

theorem bounds (r : Registers) (before : BitString) (leading trailing : List Nat) (suffix : BitString) (gap written n : Nat)
    (h : (fields r).sum+10+(master before (values r leading trailing) suffix).length+gap+written ≤ n) :
    runtime r before leading trailing suffix gap written ≤ polynomial.eval n ∧
      TransitionDecodedCycle.space r ≤ TransitionDecodedCycle.spacePolynomial.eval n := by
  obtain ⟨hc,hs,_⟩ := TransitionReusableCycle.bounds r (selectedBefore r before leading trailing) (selectedAfter trailing suffix)
    gap written n (by rw [master_eq]; exact h)
  have hl := Polynomial.eval_mono StrictChoiceLookup.withoutIndexPolynomial
    (show (master before (values r leading trailing) suffix).length ≤ n by omega)
  constructor
  · simp only [runtime,polynomial,Polynomial.eval_add]
    omega
  · exact hs

/-- A declared-list boundary stops generation even when a following list
contains enough fields to satisfy an unchecked index. The caller must clean
this rejecting tape before producing the reduction's accepting fallback. -/
theorem invalid (before : BitString) (index : Nat) (list : List Nat) (rest : List Symbol) (cap : Nat)
    (hi : list.length ≤ index) (hcap : before.length+1+(PrefixCode.nat.list.encode list).length ≤ cap) :
    ∃ k, k ≤ StrictChoiceLookup.polynomial.eval cap ∧
      steps machine ⟨.running machine.start,StrictChoiceLookup.inputTape before index list [] rest⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (before ++ [false]) list.length (index-list.length) 0 []
          ((StrictChoiceLookup.items list).map bitToSymbol ++ rest)⟩ := by
  obtain ⟨a,ha,ht⟩ := StrictChoiceLookup.withoutIndex_invalid before index list rest cap hi hcap
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject StrictChoiceLookup.withoutIndex TransitionReusableCycle.machine _ _ a ht
  exact ⟨k,Nat.le_trans hk ha,hr⟩

theorem transition_items (list : List (Transition n)) :
    StrictChoiceLookup.items (list.map Encoding.encodeTransition) =
      PrefixCode.encodeItems (UniversalBoundedNP.transitionCode n) list := by
  induction list with
  | nil => rfl
  | cons tr list ih =>
      simp only [List.map_cons,StrictChoiceLookup.items_cons,PrefixCode.encodeItems,UniversalBoundedNP.transitionCode,ih]

/-- The selector reads exactly the transition-list bytes in the frozen
universal machine encoding, not a substitute numeric pairing format. -/
theorem transition_list (list : List (Transition n)) :
    PrefixCode.nat.list.encode (list.map Encoding.encodeTransition) =
      (UniversalBoundedNP.transitionCode n).list.encode list := by
  change PrefixCode.encodeNat (list.map Encoding.encodeTransition).length ++
    StrictChoiceLookup.items (list.map Encoding.encodeTransition) = _
  rw [List.length_map,transition_items]
  rfl

theorem values_transitions (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol)
    (leading : List (Transition n)) (tr : Transition n) (trailing : List (Transition n)) :
    values (ofTransition old next width q head s tr) (leading.map Encoding.encodeTransition) (trailing.map Encoding.encodeTransition) =
      (leading ++ tr :: trailing).map Encoding.encodeTransition := by
  simp only [values,TransitionDecodedCycle.code_transition,List.map_append,List.map_cons]

end PNP.Intuitionistic.SATArithmetic.TransitionSelectedCycle
