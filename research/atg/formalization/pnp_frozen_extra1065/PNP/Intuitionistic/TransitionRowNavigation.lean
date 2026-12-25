import PNP.TM.PreservingRowLookup
import PNP.Intuitionistic.TransitionSelectedCycle

/-! Navigation from the start of the frozen universal-machine bytes to the
selected running-state row. The exterior row index is prepared by the caller.
This module establishes byte-for-byte encoding correspondence and actual
fixed-control execution; it does not yet arrange persistent loop counters. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionRowNavigation

open PNP.Strings PNP.TM PNP.Complexity PNP.TM.SegmentScan

-- Numeric rows retain the exact frozen order and unary transition codes.
def rawRow (r : UniversalBoundedNP.Row n) : PreservingRowLookup.Row :=
  (r.1.map Encoding.encodeTransition,r.2.1.map Encoding.encodeTransition,
    r.2.2.1.map Encoding.encodeTransition,r.2.2.2.map Encoding.encodeTransition)

theorem rawRow_bits (r : UniversalBoundedNP.Row n) : PreservingRowLookup.bits (rawRow r) = (UniversalBoundedNP.rowCode n).encode r := by
  simp only [PreservingRowLookup.bits,rawRow,TransitionSelectedCycle.transition_list,UniversalBoundedNP.rowCode,PrefixCode.prod,
    List.append_assoc]

theorem rawRow_items (rows : List (UniversalBoundedNP.Row n)) :
    PreservingRowLookup.items (rows.map rawRow) = PrefixCode.encodeItems (UniversalBoundedNP.rowCode n) rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp only [List.map_cons,PreservingRowLookup.items_cons,rawRow_bits,PrefixCode.encodeItems,ih]

theorem rawRow_table (rows : List (UniversalBoundedNP.Row n)) :
    PreservingRowLookup.table (rows.map rawRow) = (UniversalBoundedNP.rowCode n).list.encode rows := by
  simp only [PreservingRowLookup.table,List.length_map,rawRow_items,PrefixCode.list]

def before (states start : Nat) := PrefixCode.encodeNat states ++ List.replicate start true
def master (states start : Nat) (rows : List PreservingRowLookup.Row) :=
  PrefixCode.encodeNat states ++ PrefixCode.encodeNat start ++ PreservingRowLookup.table rows

theorem master_eq (states start : Nat) (rows : List PreservingRowLookup.Row) :
    master states start rows = before states start ++ [false] ++ PreservingRowLookup.table rows := by
  simp only [master,before,PrefixCode.encodeNat,List.append_assoc]

def rows (M : EffNTM n) := (List.ofFn (UniversalBoundedNP.rowOf M)).map rawRow

theorem frozen_master (M : EffNTM n) : master n M.start.val (rows M) = UniversalBoundedNP.encodeMachine ⟨n,M⟩ := by
  simp only [master,rows,rawRow_table,UniversalBoundedNP.encodeMachine]

theorem rows_length (M : EffNTM n) : (rows M).length = n := by
  simp only [rows,List.length_map,List.length_ofFn]

theorem symbol_index (s : Symbol) : PreservingRowLookup.symbolIndex s = Encoding.encodeSymbol s := by cases s <;> rfl

def header : TM 2 := seq PreservingChoiceLookup.field PreservingChoiceLookup.field
def machine : TM 68 := seq header PreservingRowLookup.machine

def inputTape (states start index : Nat) (rows : List PreservingRowLookup.Row) (older rest : List Symbol) :=
  RemoteCounter.layout [] 0 index older ((master states start rows).map bitToSymbol++rest)

theorem header_run (states start index : Nat) (rows : List PreservingRowLookup.Row) (older rest : List Symbol) :
    ∃ k, k ≤ states+start+2 ∧
      steps header ⟨.running header.start,inputTape states start index rows older rest⟩ k =
        ⟨.halted .accept,PreservingRowLookup.inputTape (before states start) index rows older rest⟩ := by
  have h1 : PreservingRowLookup.Scan PreservingChoiceLookup.field (PrefixCode.encodeNat states) (states+1) := by
    intro older rest
    exact ⟨states+1,Nat.le_refl _,PreservingChoiceLookup.field_run states older rest⟩
  have h2 : PreservingRowLookup.Scan PreservingChoiceLookup.field (PrefixCode.encodeNat start) (start+1) := by
    intro older rest
    exact ⟨start+1,Nat.le_refl _,PreservingChoiceLookup.field_run start older rest⟩
  obtain ⟨k,hk,ht⟩ := PreservingRowLookup.scan_seq _ _ _ _ _ _ h1 h2
    (.mark::RemoteCounter.frame 0 index older) ((PreservingRowLookup.table rows).map bitToSymbol++rest)
  refine ⟨k,by omega,?_⟩
  have he : PrefixCode.encodeNat states++PrefixCode.encodeNat start = before states start++[false] := by
    simp only [before,PrefixCode.encodeNat,List.append_assoc]
  simpa only [PreservingRowLookup.input_eq,RemoteCounter.layout,inputTape,master,he,List.map_nil,List.reverse_nil,List.nil_append,
    List.map_append,List.append_assoc] using ht

def polynomial : Polynomial := Polynomial.add PreservingRowLookup.polynomial [0,1]

theorem run_index (states start index : Nat) (rows : List PreservingRowLookup.Row) (older rest : List Symbol) (cap : Nat)
    (hi : index < rows.length) (hcap : (master states start rows).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape states start index rows older rest⟩ k =
        ⟨.halted .accept,PreservingRowLookup.outputTape (before states start) rows.length (rows.take index) (rows.drop index) older rest⟩ := by
  obtain ⟨a,ha,ht⟩ := header_run states start index rows older rest
  have hh : (before states start).length+1+(PreservingRowLookup.table rows).length ≤ cap := by
    rw [master_eq] at hcap
    simpa only [List.length_append,List.length_cons,List.length_nil] using hcap
  obtain ⟨b,hb,hu⟩ := PreservingRowLookup.valid_index (before states start) rows index older rest cap hi hh
  obtain ⟨k,hk,hv⟩ := seq_bounded_runs header PreservingRowLookup.machine _ _ _ a b .accept ht hu
  have hl : states+start+2 ≤ cap := by
    simp only [master,List.length_append,PrefixCode.encodeNat_length] at hcap
    omega
  refine ⟨k,?_,hv⟩
  simp only [polynomial,Polynomial.eval_add]
  change k ≤ PreservingRowLookup.polynomial.eval cap+(0+cap*(1+cap*0))
  omega

/-- Running state q selects raw row q. Accept/reject are encoded n and n+1
and are handled separately by the eventual synthetic-action generator. -/
theorem from_machine (M : EffNTM n) (q : Fin n) (older rest : List Symbol) :
    ∃ k, k ≤ polynomial.eval (UniversalBoundedNP.encodeMachine ⟨n,M⟩).length ∧
      steps machine ⟨.running machine.start,RemoteCounter.layout [] 0 q.val older
        ((UniversalBoundedNP.encodeMachine ⟨n,M⟩).map bitToSymbol++rest)⟩ k =
        ⟨.halted .accept,PreservingRowLookup.outputTape (before n M.start.val) n ((rows M).take q.val) ((rows M).drop q.val) older rest⟩ := by
  have hr := run_index n M.start.val q.val (rows M) older rest (UniversalBoundedNP.encodeMachine ⟨n,M⟩).length
    (by rw [rows_length]; exact q.isLt) (by rw [frozen_master]; exact Nat.le_refl _)
  simpa only [inputTape,frozen_master,rows_length] using hr

theorem invalid (states start index : Nat) (rows : List PreservingRowLookup.Row) (older rest : List Symbol) (cap : Nat)
    (hi : rows.length ≤ index) (hcap : (master states start rows).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape states start index rows older rest⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (before states start++[false]) rows.length (index-rows.length) 0 older
          ((PreservingRowLookup.items rows).map bitToSymbol++rest)⟩ := by
  obtain ⟨a,ha,ht⟩ := header_run states start index rows older rest
  have hh : (before states start).length+1+(PreservingRowLookup.table rows).length ≤ cap := by
    rw [master_eq] at hcap
    simpa only [List.length_append,List.length_cons,List.length_nil] using hcap
  obtain ⟨b,hb,hu⟩ := PreservingRowLookup.invalid_polynomial (before states start) index rows older rest cap hi hh
  obtain ⟨k,hk,hv⟩ := seq_bounded_runs header PreservingRowLookup.machine _ _ _ a b .reject ht hu
  have hl : states+start+2 ≤ cap := by
    simp only [master,List.length_append,PrefixCode.encodeNat_length] at hcap
    omega
  refine ⟨k,?_,hv⟩
  simp only [polynomial,Polynomial.eval_add]
  change k ≤ PreservingRowLookup.polynomial.eval cap+(0+cap*(1+cap*0))
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionRowNavigation
