import PNP.Intuitionistic.TransitionActionLoop

/-! The action loop reads the actual frozen machine bytes and writes all
filtered alternatives for one running state, symbol and head position. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionListSource

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource

def prepare (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (actions : List (Transition n)) :=
  actions.map (ofTransition old next width q head s)
def template (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) :=
  ofTransition old next width q head s ⟨q,s,.stay⟩

theorem codes_prepare (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (actions : List (Transition n)) :
    TransitionActionLoop.codes (prepare old next width q head s actions)=actions.map Encoding.encodeTransition := by
  simp only [TransitionActionLoop.codes,prepare,List.map_map,Function.comp_def,TransitionDecodedCycle.code_transition]

theorem compatible (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (actions : List (Transition n)) :
    TransitionActionLoop.Compatible (template old next width q head s) (prepare old next width q head s actions) := by
  intro r hr
  obtain ⟨tr,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨rfl,Encoding.encodeSymbol_lt tr.write⟩

theorem source (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (actions : List (Transition n)) :
    TransitionActionLoop.bits (prepare old next width q head s actions)=
      CNFEncoding.clauses ((actions.filter (fun tr => TableauStep.fits width head tr.move)).map (TableauStep.term old next width q head s)) := by
  induction actions with
  | nil => rfl
  | cons tr actions ih =>
    have hsingle := TransitionRegisterCycle.source_cons old next width q head s tr []
    simp only [List.append_nil,CNFEncoding.clauses] at hsingle
    have he : tr::actions=[tr]++actions := rfl
    change TransitionRegisterCycle.bits (ofTransition old next width q head s tr)++
      TransitionActionLoop.bits (prepare old next width q head s actions)=_
    rw [he,List.filter_append,List.map_append,CNFEncoding.clauses_append,hsingle,ih]

def leading (M : EffNTM n) (q : Fin n) := (TransitionRowNavigation.rows M).take q.val
def row (M : EffNTM n) (q : Fin n) := TransitionRowNavigation.rawRow (UniversalBoundedNP.rowOf M q)
def trailing (M : EffNTM n) (q : Fin n) := (TransitionRowNavigation.rows M).drop (q.val+1)

theorem leading_length (M : EffNTM n) (q : Fin n) : (leading M q).length=q.val :=
  List.length_take_of_le (by rw [TransitionRowNavigation.rows_length]; exact Nat.le_of_lt q.isLt)

theorem rows_split (M : EffNTM n) (q : Fin n) :
    TransitionTableSelection.allRows (leading M q) (row M q) (trailing M q)=TransitionRowNavigation.rows M := by
  have hi : q.val < (TransitionRowNavigation.rows M).length := by rw [TransitionRowNavigation.rows_length]; exact q.isLt
  have hget : (TransitionRowNavigation.rows M)[q.val]=row M q := by
    simp only [TransitionRowNavigation.rows,List.getElem_map,List.getElem_ofFn,row]
  have he := List.take_append_drop q.val (TransitionRowNavigation.rows M)
  rw [List.drop_eq_getElem_cons hi,hget] at he
  exact he

theorem raw_master (M : EffNTM n) (q : Fin n) (after : BitString) :
    TransitionLoadedCycle.rawMaster n M.start.val (leading M q) (row M q) (trailing M q) after =
      UniversalBoundedNP.encodeMachine ⟨n,M⟩++after := by
  rw [TransitionLoadedCycle.rawMaster,rows_split,TransitionRowNavigation.frozen_master]

def masterSize (M : EffNTM n) (q : Fin n) (s : Symbol) (after : BitString) :=
  (UniversalBoundedNP.encodeMachine ⟨n,M⟩).length+after.length+q.val+Encoding.encodeSymbol s+2

theorem master_length (M : EffNTM n) (q : Fin n) (s : Symbol) (after : BitString) :
    (TransitionTableCycle.master n M.start.val (leading M q) (row M q) (trailing M q) s after).length=
      masterSize M q s after := by
  simp only [TransitionTableCycle.master,TransitionTableSelection.master,rows_split,TransitionRowNavigation.frozen_master,
    List.length_append,PrefixCode.encodeNat_length,leading_length,TransitionRowNavigation.symbol_index,masterSize]
  omega

theorem chosen (M : EffNTM n) (q : Fin n) (s : Symbol) :
    TransitionTableSelection.chosen (row M q) s=(M.choices q s).map Encoding.encodeTransition := by
  rw [row,TransitionTableSelection.chosen_rawRow]
  cases s <;> rfl

def inputTape (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  TransitionIndexSetup.inputTape (template old next width (.running q) head s)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity action right

def actions (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :=
  prepare old next width (.running q) head s (M.choices q s)
def alternatives (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :=
  ((M.choices q s).filter (fun tr => TableauStep.fits width head tr.move)).map (TableauStep.term old next width (.running q) head s)

def machine : TM 10570 := TransitionActionLoop.machine
def required (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :=
  TransitionActionLoop.required (actions M old next width q head s)
def growth (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :=
  TransitionActionLoop.growth (actions M old next width q head s)
def consumed (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :=
  (CNFEncoding.clauses (alternatives M old next width q head s)).length+(M.choices q s).length

def measure (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity : Nat) :=
  (fields (template old next width (.running q) head s)).sum+
    TransitionActionLoop.weight (actions M old next width q head s)+(M.choices q s).length+
    masterSize M q s after+gap+word.length+capacity+20

theorem run (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9 ≤ gap) (hc : required M old next width q head s ≤ capacity)
    (hn : measure M old next width q head s after word gap capacity ≤ limit) :
    ∃ k, k ≤ TransitionActionLoop.polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width q head s 0 after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width q head s (M.choices q s).length after
            (word++CNFEncoding.clauses (alternatives M old next width q head s))
            (gap+growth M old next width q head s) (capacity-consumed M old next width q head s) right) := by
  have hq : (template old next width (.running q) head s).oldState=(leading M q).length := by
    rw [leading_length]; rfl
  have hs : (template old next width (.running q) head s).readSymbol=PreservingRowLookup.symbolIndex s := by
    rw [TransitionRowNavigation.symbol_index]; rfl
  have he : TransitionTableSelection.chosen (row M q) s=[]++TransitionActionLoop.codes (actions M old next width q head s) := by
    simp only [List.nil_append,actions,codes_prepare,chosen]
  obtain ⟨k,hk,actual,ht,heq⟩ := TransitionActionLoop.run_polynomial (template old next width (.running q) head s)
    n M.start.val (leading M q) (row M q) (trailing M q) s [] (actions M old next width q head s) after word gap capacity limit right
    hq hs he (compatible old next width (.running q) head s (M.choices q s)) hg hc (by
      simpa only [actions,prepare,List.length_map,master_length,List.length_nil,Nat.add_zero,measure] using hn)
  refine ⟨k,hk,actual,?_,?_⟩
  · simpa only [TransitionActionStep.inputTape,raw_master,inputTape,List.length_nil,machine] using ht
  · have hsource : TransitionActionLoop.bits (actions M old next width q head s)=
        CNFEncoding.clauses (alternatives M old next width q head s) :=
      source old next width (.running q) head s (M.choices q s)
    simp only [TransitionActionLoop.consumed,hsource] at heq
    simpa only [TransitionActionStep.inputTape,raw_master,inputTape,actions,prepare,List.length_map,List.length_nil,
      Nat.zero_add,growth,consumed] using heq

def preparedSize (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity : Nat) :=
  (fields (template old next width (.running q) head s)).sum+masterSize M q s after+
    gap+word.length+capacity+20
def polynomial : Polynomial := TransitionActionLoop.preparedPolynomial

theorem run_prepared (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9 ≤ gap) (hc : required M old next width q head s ≤ capacity)
    (hn : preparedSize M old next width q head s after word gap capacity ≤ limit) :
    ∃ k, k ≤ polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width q head s 0 after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width q head s (M.choices q s).length after
            (word++CNFEncoding.clauses (alternatives M old next width q head s))
            (gap+growth M old next width q head s) (capacity-consumed M old next width q head s) right) := by
  have hq : (template old next width (.running q) head s).oldState=(leading M q).length := by
    rw [leading_length]; rfl
  have hs : (template old next width (.running q) head s).readSymbol=PreservingRowLookup.symbolIndex s := by
    rw [TransitionRowNavigation.symbol_index]; rfl
  have he : TransitionTableSelection.chosen (row M q) s=[]++TransitionActionLoop.codes (actions M old next width q head s) := by
    simp only [List.nil_append,actions,codes_prepare,chosen]
  obtain ⟨k,hk,actual,ht,heq⟩ := TransitionActionLoop.run_prepared (template old next width (.running q) head s)
    n M.start.val (leading M q) (row M q) (trailing M q) s [] (actions M old next width q head s) after word gap capacity limit right
    hq hs he (compatible old next width (.running q) head s (M.choices q s)) hg hc (by
      simpa only [master_length,List.length_nil,Nat.add_zero,preparedSize] using hn)
  refine ⟨k,hk,actual,?_,?_⟩
  · simpa only [TransitionActionStep.inputTape,raw_master,inputTape,List.length_nil,machine] using ht
  · have hsource : TransitionActionLoop.bits (actions M old next width q head s)=
        CNFEncoding.clauses (alternatives M old next width q head s) :=
      source old next width (.running q) head s (M.choices q s)
    simp only [TransitionActionLoop.consumed,hsource] at heq
    simpa only [TransitionActionStep.inputTape,raw_master,inputTape,actions,prepare,List.length_map,List.length_nil,
      Nat.zero_add,growth,consumed] using heq

end PNP.Intuitionistic.SATArithmetic.TransitionListSource
