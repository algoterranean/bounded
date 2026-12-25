import PNP.Intuitionistic.TransitionStateLoop
import PNP.Intuitionistic.TransitionHaltStates

/-! All transition alternatives for one retained head position: running rows
followed by the accepting and rejecting synthetic halt rows. State, symbol
and action return to zero. Only emitted bits consume output capacity. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHeadSource

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource

def haltRegisters (old next states width head : Nat) :=
  TransitionStateLoop.registers old next states width head states
def runningBits (M : EffNTM n) (old next width head : Nat) :=
  TransitionStateLoop.bits M old next width head (List.finRange n)
def haltBits (old next states width head : Nat) :=
  TransitionHaltStates.bits (haltRegisters old next states width head)
def bits (M : EffNTM n) (old next width head : Nat) := runningBits M old next width head++haltBits old next n width head
def growth (M : EffNTM n) (old next width head : Nat) :=
  TransitionStateLoop.growth M old next width head (List.finRange n)
def required (M : EffNTM n) (old next width head : Nat) :=
  TransitionStateLoop.required M old next width head (List.finRange n)+n+1+
    TransitionHaltStates.required (haltRegisters old next n width head)
def machine : TM 110774 := seq TransitionStateLoop.machine TransitionHaltStates.machine
def polynomial : Polynomial := Polynomial.add TransitionStateLoop.polynomial TransitionHaltStates.polynomial
def measure (M : EffNTM n) (old next width head : Nat) (after word : BitString) (gap capacity : Nat) :=
  TransitionStateLoop.measure M old next width head (List.finRange n) after word gap capacity

theorem halt_size (M : EffNTM n) (old next width head : Nat) (after : BitString) :
    TransitionHaltStates.sourceSize (haltRegisters old next n width head)+
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length≤TransitionStateLoop.commonSize M old next width head after := by
  simp only [TransitionHaltStates.sourceSize,haltRegisters,TransitionStateLoop.registers,
    TransitionDecodedCycle.context,List.sum_cons,List.sum_nil,List.length_append,TransitionStateLoop.commonSize]; omega

theorem halt_bits_le (old next states width head : Nat) :
    (haltBits old next states width head).length≤TransitionHaltStates.required (haltRegisters old next states width head) := by
  have ha := TransitionHaltStates.first_le (haltRegisters old next states width head)
  have hb := TransitionHaltStates.second_le (haltRegisters old next states width head)
  simp only [haltBits,TransitionHaltStates.bits,List.length_append,TransitionHaltStates.required]; omega

theorem run (M : EffNTM n) (old next width head : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width head≤capacity)
    (hn : measure M old next width head after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width head 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width head 0 after (word++bits M old next width head)
            (gap+growth M old next width head) (capacity-(bits M old next width head).length) right) := by
  have hr := TransitionStateLoop.consumed_le M old next width head (List.finRange n)
  change (runningBits M old next width head).length+(List.finRange n).length≤_ at hr
  rw [List.length_finRange] at hr
  have hh := halt_bits_le old next n width head
  have hspace : (runningBits M old next width head).length+n+
      TransitionHaltStates.required (haltRegisters old next n width head)≤capacity := by
    simp only [required] at hc; omega
  have hcap : TransitionHaltStates.required (haltRegisters old next n width head)≤capacity-((runningBits M old next width head).length+n) := by
    simp only [required] at hc; omega
  obtain ⟨a,ha,middle,ht,heq⟩ := TransitionStateLoop.run_polynomial M old next width head 0 (List.finRange n)
    after word gap capacity limit right (TransitionStateLoop.sequential_finRange n) hg
    (by simp only [required] at hc; omega) hn
  simp only [TransitionStateLoop.consumed,List.length_finRange] at heq
  have hsize := halt_size M old next width head after
  obtain ⟨b,hb,output,hu,hout⟩ := TransitionHaltStates.run (haltRegisters old next n width head)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++runningBits M old next width head)
    (gap+growth M old next width head) (capacity-((runningBits M old next width head).length+n)) 0 limit right rfl hcap (by
      simp only [TransitionHaltStates.measure,List.length_append]
      simp only [TransitionHaltStates.sourceSize,List.length_append] at hsize
      simp only [measure,TransitionStateLoop.measure] at hn
      change _≤limit
      change _+growth M old next width head+gap+word.length+capacity≤limit at hn
      omega)
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionHaltStates.machine heq hu
  obtain ⟨k,hk,hfinal⟩ := seq_bounded_runs TransitionStateLoop.machine TransitionHaltStates.machine _ _ _ a b .accept ht hactual
  refine ⟨k,by rw [polynomial,Polynomial.eval_add]; omega,actual,hfinal,?_⟩
  have he : capacity-((runningBits M old next width head).length+n)-(haltBits old next n width head).length+n=
      capacity-(bits M old next width head).length := by
    simp only [bits,List.length_append]; omega
  have hout' := hphysical.trans hout
  change Tape.TapeEquiv actual (TransitionStateLoop.inputTape M old next width head 0 after
    ((word++runningBits M old next width head)++haltBits old next n width head) (gap+growth M old next width head)
    (capacity-((runningBits M old next width head).length+n)-(haltBits old next n width head).length+n) right) at hout'
  rw [he] at hout'
  simpa only [bits,List.append_assoc] using hout'

def alternatives (M : EffNTM n) (old next width head : Nat) :=
  (TableauStep.states n).flatMap fun q => TableauStep.symbols.flatMap fun s =>
    ((TableauStep.actions M q s).filter (fun tr => TableauStep.fits width head tr.move)).map
      (TableauStep.term old next width q head s)

theorem source (M : EffNTM n) (old next width head : Nat) :
    bits M old next width head=CNFEncoding.clauses (alternatives M old next width head) := by
  have hh : haltBits old next n width head=CNFEncoding.clauses (([HaltState.accept,HaltState.reject]).flatMap fun h =>
      TableauStep.symbols.map fun s => TableauStep.term old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩) :=
    TransitionHaltStates.source n old next width head
  rw [bits,runningBits,TransitionStateLoop.source,hh]
  simp only [alternatives,TableauStep.states,List.flatMap_append,List.flatMap_map,CNFEncoding.clauses_append,
    TransitionListSource.alternatives,TableauStep.actions,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    TableauStep.symbols,List.filter_cons,TableauStep.fits,List.filter_nil,List.map_cons,List.map_nil,
    ite_true,List.cons_append,List.nil_append]

def preparedSize (M : EffNTM n) (old next width head : Nat) (after word : BitString) (gap capacity : Nat) :=
  TransitionStateLoop.preparedSize M old next width head after word gap capacity
def preparedPolynomial : Polynomial := Polynomial.compose polynomial [0,1,4,4]

theorem run_prepared (M : EffNTM n) (old next width head : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width head≤capacity)
    (hn : preparedSize M old next width head after word gap capacity≤limit) :
    ∃ k, k≤preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width head 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width head 0 after (word++bits M old next width head)
            (gap+growth M old next width head) (capacity-(bits M old next width head).length) right) := by
  have hsize : TransitionStateLoop.commonSize M old next width head after≤limit := by
    simp only [preparedSize,TransitionStateLoop.preparedSize] at hn; omega
  have hstates := TransitionStateLoop.states_le M old next width head after
  have hb := (TransitionStateLoop.data_bounds M old next width head (List.finRange n) after limit hsize
    (by rw [List.length_finRange]; omega)).1
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width head after word gap capacity
    (limit+limit*(4*(limit*limit)+4*limit)) right hg hc (by
      simp only [preparedSize,TransitionStateLoop.preparedSize] at hn
      simp only [measure,TransitionStateLoop.measure]; omega)
  refine ⟨k,?_,actual,ht,heq⟩
  have hp : Polynomial.eval [0,1,4,4] limit=limit+limit*(4*(limit*limit)+4*limit) := by
    simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one]
    simp only [Nat.mul_assoc,Nat.mul_comm]; omega
  simpa only [preparedPolynomial,Polynomial.eval_compose,hp] using hk

def workspacePolynomial : Polynomial := Polynomial.add TransitionStateLoop.workspacePolynomial TransitionHaltStates.workspacePolynomial

theorem required_bound (M : EffNTM n) (old next width head : Nat) (after : BitString) (limit : Nat)
    (hn : TransitionStateLoop.commonSize M old next width head after≤limit) :
    required M old next width head≤workspacePolynomial.eval limit := by
  have hs := TransitionStateLoop.states_le M old next width head after
  have ha := TransitionStateLoop.required_bound M old next width head (List.finRange n) after limit hn
    (by rw [List.length_finRange]; omega)
  have hsize := halt_size M old next width head after
  have hb := TransitionHaltStates.required_bound (haltRegisters old next n width head) limit (by omega)
  rw [workspacePolynomial,Polynomial.eval_add]
  exact Nat.add_le_add ha hb

end PNP.Intuitionistic.SATArithmetic.TransitionHeadSource
