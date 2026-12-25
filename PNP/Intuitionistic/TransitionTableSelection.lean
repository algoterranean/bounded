import PNP.Intuitionistic.TransitionRowNavigation
import PNP.TM.RemoteCounterPromote

/-! One fixed controller hands a prepared exterior counter stack through row,
symbol and strict action selection. Used row/symbol counters become binary
prefix fields; no master bits move. The action counter remains available for
the existing eraser/decoder interface. Persistent counter creation is separate. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionTableSelection

open PNP.Strings PNP.TM PNP.Complexity
open PreservingRowLookup (Row symbolIndex listBits leadingLists remainingLists)

def chosen (r : Row) : Symbol → List Nat
  | .zero => r.1 | .one => r.2.1 | .blank => r.2.2.1 | .mark => r.2.2.2

def laterLists (r : Row) : Symbol → List (List Nat)
  | .zero => [r.2.1,r.2.2.1,r.2.2.2] | .one => [r.2.2.1,r.2.2.2]
  | .blank => [r.2.2.2] | .mark => []

theorem remaining_eq (r : Row) (s : Symbol) :
    listBits (remainingLists r s) = PrefixCode.nat.list.encode (chosen r s) ++ listBits (laterLists r s) := by
  cases s <;> rfl

def allRows (leading : List Row) (r : Row) (trailing : List Row) := leading++r::trailing

def rowPrefix (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) :=
  PreservingRowLookup.selectedPrefix (TransitionRowNavigation.before states start) (allRows leading r trailing).length leading

def symbolPrefix (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) :=
  RemoteCounterPromote.promotedPrefix leading.length (rowPrefix states start leading r trailing)

def listPrefix (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol) :=
  RemoteCounterPromote.promotedPrefix (symbolIndex s)
    (symbolPrefix states start leading r trailing++listBits (leadingLists r s))

def listAfter (r : Row) (trailing : List Row) (s : Symbol) := listBits (laterLists r s)++PreservingRowLookup.items trailing

def master (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol) :=
  PrefixCode.encodeNat (symbolIndex s)++PrefixCode.encodeNat leading.length++
    TransitionRowNavigation.master states start (allRows leading r trailing)

theorem master_split (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol) :
    master states start leading r trailing s = listPrefix states start leading r trailing s++
      PrefixCode.nat.list.encode (chosen r s)++listAfter r trailing s := by
  simp only [master,listPrefix,symbolPrefix,RemoteCounterPromote.promotedPrefix,rowPrefix,
    TransitionRowNavigation.master_eq,PreservingRowLookup.table,PreservingRowLookup.selectedPrefix,
    StrictChoiceLookup.headerPrefix,allRows,PreservingRowLookup.items_append,PreservingRowLookup.items_cons,
    PreservingRowLookup.symbol_split r s,remaining_eq,listAfter,List.append_assoc]

def inputTape (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (older rest : List Symbol) :=
  TransitionRowNavigation.inputTape states start leading.length (allRows leading r trailing)
    (RemoteCounter.frame 0 (symbolIndex s) (RemoteCounter.frame 0 action older)) rest

def navigationOutput (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (older rest : List Symbol) :=
  RemoteCounter.layout (listPrefix states start leading r trailing s) 0 action older
    ((PrefixCode.nat.list.encode (chosen r s)++listAfter r trailing s).map bitToSymbol++rest)

def rowTail : TM 75 := seq TransitionRowNavigation.machine RemoteCounterPromote.machine
def symbolTail : TM 29 := seq PreservingRowLookup.symbolMachine RemoteCounterPromote.machine
def navigation : TM 104 := seq rowTail symbolTail

def navigationPolynomial : Polynomial := Polynomial.add TransitionRowNavigation.polynomial
  (Polynomial.add PreservingRowLookup.symbolPolynomial [10,8])

theorem navigation_run (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (older rest : List Symbol) (cap : Nat)
    (hcap : (master states start leading r trailing s).length ≤ cap) :
    ∃ k, k ≤ navigationPolynomial.eval cap ∧
      steps navigation ⟨.running navigation.start,inputTape states start leading r trailing s action older rest⟩ k =
        ⟨.halted .accept,navigationOutput states start leading r trailing s action older rest⟩ := by
  let P := rowPrefix states start leading r trailing
  let Q := symbolPrefix states start leading r trailing
  let R := (PreservingRowLookup.items trailing).map bitToSymbol++rest
  let F := RemoteCounter.frame 0 action older
  have hm : (TransitionRowNavigation.master states start (allRows leading r trailing)).length ≤ cap := by
    simp only [master,List.length_append] at hcap; omega
  have hmain := master_split states start leading r trailing s
  have hsize : symbolIndex s+1+(leading.length+1)+(P.length+(PreservingRowLookup.bits r).length+
      (PreservingRowLookup.items trailing).length) ≤ cap := by
    simp only [master,TransitionRowNavigation.master_eq,PreservingRowLookup.table,allRows,
      PreservingRowLookup.items_append,PreservingRowLookup.items_cons,List.length_append,PrefixCode.encodeNat_length] at hcap
    simpa only [P,rowPrefix,PreservingRowLookup.selectedPrefix,StrictChoiceLookup.headerPrefix,allRows,
      List.length_append,PrefixCode.encodeNat_length,Nat.add_assoc] using hcap
  obtain ⟨a,ha,ht⟩ := TransitionRowNavigation.run_index states start leading.length (allRows leading r trailing)
    (RemoteCounter.frame 0 (symbolIndex s) F) rest cap
    (by simp only [allRows,List.length_append,List.length_cons]; omega) hm
  have ht' : steps TransitionRowNavigation.machine
      ⟨.running TransitionRowNavigation.machine.start,inputTape states start leading r trailing s action older rest⟩ a =
      ⟨.halted .accept,RemoteCounter.layout P 0 leading.length (RemoteCounter.frame 0 (symbolIndex s) F)
        ((PreservingRowLookup.bits r).map bitToSymbol++R)⟩ := by
    simpa only [inputTape,PreservingRowLookup.outputTape,allRows,List.take_left,List.drop_left,
      PreservingRowLookup.items_cons,List.map_append,List.append_assoc,P,R] using ht
  obtain ⟨first,later,he⟩ := PreservingRowLookup.nonempty r
  have hpromote := RemoteCounterPromote.next P leading.length (symbolIndex s) first F (later.map bitToSymbol++R)
  have hp : steps RemoteCounterPromote.machine
      ⟨.running RemoteCounterPromote.machine.start,RemoteCounter.layout P 0 leading.length (RemoteCounter.frame 0 (symbolIndex s) F)
        ((PreservingRowLookup.bits r).map bitToSymbol++R)⟩ (2*P.length+2*leading.length+5) =
      ⟨.halted .accept,RemoteCounter.layout Q 0 (symbolIndex s) F ((PreservingRowLookup.bits r).map bitToSymbol++R)⟩ := by
    simpa only [he,List.map_cons,List.cons_append,Q,symbolPrefix] using hpromote
  obtain ⟨b,hb,hu⟩ := seq_bounded_runs TransitionRowNavigation.machine RemoteCounterPromote.machine _ _ _ a
    (2*P.length+2*leading.length+5) .accept ht' hp
  obtain ⟨c,hc,hv⟩ := PreservingRowLookup.symbol_run r s Q F R cap (by
    change (PrefixCode.encodeNat leading.length++P).length+(PreservingRowLookup.bits r).length ≤ cap
    simp only [List.length_append,PrefixCode.encodeNat_length]; omega)
  obtain ⟨first,later,he⟩ := PreservingRowLookup.list_nonempty (chosen r s)
  have hpromote := RemoteCounterPromote.next (Q++listBits (leadingLists r s)) (symbolIndex s) action first older
    (later.map bitToSymbol++(listBits (laterLists r s)).map bitToSymbol++R)
  have hp' : steps RemoteCounterPromote.machine
      ⟨.running RemoteCounterPromote.machine.start,RemoteCounter.layout (Q++listBits (leadingLists r s)) 0 (symbolIndex s) F
        ((listBits (remainingLists r s)).map bitToSymbol++R)⟩
      (2*(Q++listBits (leadingLists r s)).length+2*symbolIndex s+5) =
      ⟨.halted .accept,navigationOutput states start leading r trailing s action older rest⟩ := by
    simpa only [remaining_eq,he,List.map_append,List.map_cons,List.cons_append,List.append_assoc,
      navigationOutput,listPrefix,listAfter,R,Q,F] using hpromote
  obtain ⟨d,hd,hw⟩ := seq_bounded_runs PreservingRowLookup.symbolMachine RemoteCounterPromote.machine _ _ _ c
    (2*(Q++listBits (leadingLists r s)).length+2*symbolIndex s+5) .accept hv hp'
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs rowTail symbolTail _ _ _ b d .accept hu hw
  have hq : (Q++listBits (leadingLists r s)).length ≤ cap := by
    rw [hmain] at hcap
    simp only [listPrefix,RemoteCounterPromote.promotedPrefix,List.length_append] at hcap
    simp only [Q,List.length_append]
    omega
  refine ⟨k,?_,hr⟩
  simp only [navigationPolynomial,Polynomial.eval_add]
  change k ≤ TransitionRowNavigation.polynomial.eval cap+(PreservingRowLookup.symbolPolynomial.eval cap+(10+cap*(8+cap*0)))
  omega

private def EndsZero (word : BitString) := ∃ before, word = before++[false]

private theorem append_zero (before after : BitString) (h : EndsZero after) : EndsZero (before++after) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨before++p,by rw [hp,List.append_assoc]⟩

private theorem nat_zero (value : Nat) : EndsZero (PrefixCode.encodeNat value) := ⟨_,rfl⟩

private theorem nat_items_zero (values : List Nat) (before : BitString) (h : EndsZero before) :
    EndsZero (before++StrictChoiceLookup.items values) := by
  induction values generalizing before with
  | nil => simpa only [StrictChoiceLookup.items,PrefixCode.encodeItems,List.append_nil] using h
  | cons v vs ih =>
    simpa only [StrictChoiceLookup.items_cons,List.append_assoc] using
      ih (before++PrefixCode.encodeNat v) (append_zero _ _ (nat_zero v))

private theorem list_zero (values : List Nat) : EndsZero (PrefixCode.nat.list.encode values) :=
  nat_items_zero values _ (nat_zero values.length)

private theorem row_zero (r : Row) : EndsZero (PreservingRowLookup.bits r) :=
  append_zero _ _ (list_zero r.2.2.2)

private theorem row_items_zero (rows : List Row) (before : BitString) (h : EndsZero before) :
    EndsZero (before++PreservingRowLookup.items rows) := by
  induction rows generalizing before with
  | nil => simpa only [PreservingRowLookup.items,PreservingBlockLookup.items,List.append_nil] using h
  | cons r rows ih =>
    simpa only [PreservingRowLookup.items_cons,List.append_assoc] using
      ih (before++PreservingRowLookup.bits r) (append_zero _ _ (row_zero r))

private theorem lists_zero (lists : List (List Nat)) (before : BitString) (h : EndsZero before) :
    EndsZero (before++listBits lists) := by
  induction lists generalizing before with
  | nil => simpa only [listBits,PreservingBlockLookup.items,List.append_nil] using h
  | cons v vs ih =>
    simpa only [listBits,PreservingBlockLookup.items,List.append_assoc] using
      ih (before++PrefixCode.nat.list.encode v) (append_zero _ _ (list_zero v))

def listBefore (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol) :=
  (listPrefix states start leading r trailing s).dropLast

/-- The physical symbol-list cursor supplies the preceding zero required by
StrictChoiceGuard, including the zero-symbol list of the very first row. -/
theorem listPrefix_eq (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol) :
    listPrefix states start leading r trailing s = listBefore states start leading r trailing s++[false] := by
  have hr : EndsZero (rowPrefix states start leading r trailing) :=
    row_items_zero leading _ (append_zero _ _ (nat_zero _))
  have hs : EndsZero (symbolPrefix states start leading r trailing) := append_zero _ _ hr
  have hl : EndsZero (listPrefix states start leading r trailing s) :=
    append_zero _ _ (lists_zero (leadingLists r s) _ hs)
  obtain ⟨p,hp⟩ := hl
  simp only [listBefore,hp,List.dropLast_concat]

theorem navigationOutput_eq (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (older rest : List Symbol) :
    navigationOutput states start leading r trailing s action older rest =
      StrictChoiceLookup.inputTape (listBefore states start leading r trailing s) action (chosen r s) older
        ((listAfter r trailing s).map bitToSymbol++rest) := by
  rw [StrictChoiceLookup.input_eq]
  simp only [navigationOutput,listPrefix_eq,List.map_append,List.append_assoc]

theorem list_cap (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol) (cap : Nat)
    (hcap : (master states start leading r trailing s).length ≤ cap) :
    (listBefore states start leading r trailing s).length+1+(PrefixCode.nat.list.encode (chosen r s)).length ≤ cap := by
  rw [master_split,listPrefix_eq] at hcap
  simp only [List.length_append,List.length_cons,List.length_nil] at hcap
  omega

def machine : TM 135 := seq navigation StrictChoiceLookup.machine
def polynomial : Polynomial := Polynomial.add navigationPolynomial StrictChoiceLookup.polynomial

theorem valid (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (older rest : List Symbol) (cap : Nat)
    (hi : action < (chosen r s).length) (hcap : (master states start leading r trailing s).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape states start leading r trailing s action older rest⟩ k =
        ⟨.halted .accept,StrictChoiceLookup.outputTape (listBefore states start leading r trailing s) (chosen r s).length
          ((chosen r s).take action) ((chosen r s).drop action) older ((listAfter r trailing s).map bitToSymbol++rest)⟩ := by
  obtain ⟨a,ha,ht⟩ := navigation_run states start leading r trailing s action older rest cap hcap
  rw [navigationOutput_eq] at ht
  obtain ⟨b,hb,hu⟩ := StrictChoiceLookup.valid_index (listBefore states start leading r trailing s) (chosen r s) action older
    ((listAfter r trailing s).map bitToSymbol++rest) cap hi (list_cap states start leading r trailing s cap hcap)
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs navigation StrictChoiceLookup.machine _ _ _ a b .accept ht hu
  exact ⟨k,by simp only [polynomial,Polynomial.eval_add]; omega,hr⟩

theorem invalid (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (older rest : List Symbol) (cap : Nat)
    (hi : (chosen r s).length ≤ action) (hcap : (master states start leading r trailing s).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape states start leading r trailing s action older rest⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (listPrefix states start leading r trailing s) (chosen r s).length
          (action-(chosen r s).length) 0 older
          ((StrictChoiceLookup.items (chosen r s)++listAfter r trailing s).map bitToSymbol++rest)⟩ := by
  obtain ⟨a,ha,ht⟩ := navigation_run states start leading r trailing s action older rest cap hcap
  rw [navigationOutput_eq] at ht
  obtain ⟨b,hb,hu⟩ := StrictChoiceLookup.invalid_polynomial (listBefore states start leading r trailing s) action (chosen r s) older
    ((listAfter r trailing s).map bitToSymbol++rest) cap hi (list_cap states start leading r trailing s cap hcap)
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs navigation StrictChoiceLookup.machine _ _ _ a b .reject ht hu
  exact ⟨k,by simp only [polynomial,Polynomial.eval_add]; omega,by
    simpa only [listPrefix_eq,List.map_append,List.append_assoc] using hr⟩

def withoutIndex : TM 144 := seq navigation StrictChoiceLookup.withoutIndex
def withoutIndexPolynomial : Polynomial := Polynomial.add navigationPolynomial StrictChoiceLookup.withoutIndexPolynomial

theorem withoutIndex_valid (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (first : List Nat) (value : Nat) (last : List Nat) (rest : List Symbol) (cap : Nat)
    (he : chosen r s = first++value::last) (hcap : (master states start leading r trailing s).length ≤ cap) :
    ∃ k, k ≤ withoutIndexPolynomial.eval cap ∧ ∃ output,
      steps withoutIndex ⟨.running withoutIndex.start,inputTape states start leading r trailing s first.length [] rest⟩ k =
        ⟨.halted .accept,output⟩ ∧
      Tape.TapeEquiv output (RetainedStart.copyTape
        (StrictChoiceLookup.selectedPrefix (listBefore states start leading r trailing s) (chosen r s).length first) 0
        ((StrictChoiceLookup.items (value::last)++listAfter r trailing s).map bitToSymbol++rest)) := by
  obtain ⟨a,ha,ht⟩ := navigation_run states start leading r trailing s first.length [] rest cap hcap
  rw [navigationOutput_eq,he] at ht
  have hc := list_cap states start leading r trailing s cap hcap
  rw [he] at hc
  obtain ⟨b,hb,output,hu,hv⟩ := StrictChoiceLookup.withoutIndex_valid (listBefore states start leading r trailing s) first value last
    ((listAfter r trailing s).map bitToSymbol++rest) cap hc
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs navigation StrictChoiceLookup.withoutIndex _ _ _ a b .accept ht hu
  exact ⟨k,by simp only [withoutIndexPolynomial,Polynomial.eval_add]; omega,output,hr,by
    simpa only [he,List.map_append,List.append_assoc] using hv⟩

theorem chosen_rawRow (row : UniversalBoundedNP.Row n) (s : Symbol) :
    chosen (TransitionRowNavigation.rawRow row) s = (row.get s).map Encoding.encodeTransition := by
  cases s <;> rfl

theorem chosen_transition (M : EffNTM n) (q : Fin n) (s : Symbol) (first last : List (Transition n)) (tr : Transition n)
    (he : M.choices q s = first++tr::last) (old next width head : Nat) :
    chosen (TransitionRowNavigation.rawRow (UniversalBoundedNP.rowOf M q)) s =
      TransitionSelectedCycle.values (TransitionPositionSource.ofTransition old next width (.running q) head s tr)
        (first.map Encoding.encodeTransition) (last.map Encoding.encodeTransition) := by
  have hg : (UniversalBoundedNP.rowOf M q).get s = M.choices q s := by cases s <;> rfl
  rw [chosen_rawRow,hg,he,TransitionSelectedCycle.values_transitions]

theorem decision (states start : Nat) (leading : List Row) (r : Row) (trailing : List Row) (s : Symbol)
    (action : Nat) (older rest : List Symbol) (cap : Nat)
    (hcap : (master states start leading r trailing s).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧ ∃ output,
      steps machine ⟨.running machine.start,inputTape states start leading r trailing s action older rest⟩ k =
        ⟨.halted (if action < (chosen r s).length then .accept else .reject),output⟩ := by
  by_cases hi : action < (chosen r s).length
  · obtain ⟨k,hk,ht⟩ := valid states start leading r trailing s action older rest cap hi hcap
    exact ⟨k,hk,_,by simpa only [hi,↓reduceIte] using ht⟩
  · obtain ⟨k,hk,ht⟩ := invalid states start leading r trailing s action older rest cap (by omega) hcap
    exact ⟨k,hk,_,by simpa only [hi,↓reduceIte] using ht⟩

/-- A bad row index rejects in the initial navigation, before either counter
promotion, symbol traversal or action selection. -/
theorem invalid_row (states start index : Nat) (rows : List Row) (s : Symbol) (action : Nat)
    (older rest : List Symbol) (cap : Nat) (hi : rows.length ≤ index)
    (hcap : (TransitionRowNavigation.master states start rows).length ≤ cap) :
    ∃ k, k ≤ TransitionRowNavigation.polynomial.eval cap ∧ ∃ output,
      steps machine ⟨.running machine.start,TransitionRowNavigation.inputTape states start index rows
        (RemoteCounter.frame 0 (symbolIndex s) (RemoteCounter.frame 0 action older)) rest⟩ k =
        ⟨.halted .reject,output⟩ := by
  obtain ⟨a,ha,ht⟩ := TransitionRowNavigation.invalid states start index rows
    (RemoteCounter.frame 0 (symbolIndex s) (RemoteCounter.frame 0 action older)) rest cap hi hcap
  obtain ⟨b,hb,hu⟩ := seq_bounded_reject TransitionRowNavigation.machine RemoteCounterPromote.machine _ _ a ht
  obtain ⟨c,hc,hv⟩ := seq_bounded_reject rowTail symbolTail _ _ b hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject navigation StrictChoiceLookup.machine _ _ c hv
  exact ⟨k,by omega,_,hr⟩

end PNP.Intuitionistic.SATArithmetic.TransitionTableSelection
