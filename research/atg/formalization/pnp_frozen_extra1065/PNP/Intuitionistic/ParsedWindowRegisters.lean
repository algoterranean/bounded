import PNP.Intuitionistic.ParsedInstanceFields
import PNP.Intuitionistic.TableauDimensions
import PNP.TM.UnaryRegisterProgram

/-! Prepare window and initial-cell counts from the actual raw parser's
decoded input-length and clock fields. One fixed arithmetic program retains
both inputs and the binary input, with no input-dependent finite control. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedWindowRegisters

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.Complexity

def program : UnaryRegisterProgram.Program 2 :=
  .add ⟨0,by decide⟩ <| .add ⟨1,by decide⟩ <| .add ⟨1,by decide⟩ <| .offset 4 <| .save <|
  .add ⟨1,by decide⟩ <| .offset 2 <| .save <|
  .add ⟨0,by decide⟩ <| .add ⟨1,by decide⟩ <| .offset 1 <| .save <|
  .add ⟨1,by decide⟩ <| .offset 1 <| .save .done

def fields (input : BitString) (clock : Nat) : List Nat :=
  [input.length,clock,WindowHistory.width input clock,clock+2,input.length+clock+1,clock+1]

def layout (input : BitString) (counts : List Nat) (word : BitString) (capacity : Nat)
    (left right : List Symbol) : Tape :=
  MarkedFieldOutput.tape [input.map bitToSymbol] (UnaryFieldOutput.data counts 0 word capacity right) left

def machine := MarkedFieldOutput.through (UnaryRegisterProgram.machine program) 1
def allocated (input : BitString) (clock : Nat) : Nat := 2*input.length+5*clock+12
def runtime (input : BitString) (clock written : Nat) : Nat :=
  UnaryRegisterProgram.runtime program [input.length,clock] 0 written+2*input.length+4

theorem eval_program (input : BitString) (clock : Nat) :
    UnaryRegisterProgram.eval program [input.length,clock] 0=(fields input clock,0) := by
  simp only [program,UnaryRegisterProgram.eval,UnaryFieldArithmetic.lookup,fields,
    WindowHistory.width,List.cons_append,List.nil_append,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Nat.zero_add]
  rw [show input.length+clock+clock+4=input.length+2*clock+4 by omega]

theorem space_eq (input : BitString) (clock : Nat) :
    UnaryRegisterProgram.space program [input.length,clock] 0=allocated input clock := by
  have h := UnaryRegisterProgram.eval_measure program [input.length,clock] 0
  rw [eval_program] at h
  simp only [fields,WindowHistory.width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at h
  unfold allocated
  omega

theorem input_layout (input : BitString) (clock : Nat) (older : List Symbol) :
    layout input [input.length,clock] [] 0 older []=ParsedInstanceFields.outputTape input clock older := rfl

theorem blank_tail (input : BitString) (counts : List Nat) (word : BitString)
    (capacity : Nat) (left : List Symbol) :
    TapeEquiv (layout input counts word capacity left []) (layout input counts word 0 left []) := by
  refine ⟨rfl,ListEquiv.refl _,?_⟩
  change ListEquiv (input.map bitToSymbol ++ .mark :: UnaryFieldOutput.data counts 0 word capacity [])
    (input.map bitToSymbol ++ .mark :: UnaryFieldOutput.data counts 0 word 0 [])
  have h := append_equiv (input.map bitToSymbol ++ [.mark])
    (show ListEquiv (UnaryFieldOutput.data counts 0 word capacity []) (UnaryFieldOutput.data counts 0 word 0 []) by
      rw [UnaryFieldOutput.data_blank_tail]
      exact trailing_blanks_equiv _ _)
  simpa only [List.append_assoc,List.singleton_append] using h

theorem run (input word : BitString) (clock spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime input clock word.length ∧
      steps machine ⟨.running machine.start,layout input [input.length,clock] word
        (allocated input clock+spare+1) left right⟩ k =
          ⟨.halted .accept,layout input (fields input clock) word (spare+1) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := UnaryRegisterProgram.run program [input.length,clock] 0 word spare
    (MarkedFieldOutput.frame [input.map bitToSymbol] left) right rfl
  rw [eval_program,space_eq] at ht
  obtain ⟨k,hk,hr⟩ := MarkedFieldOutput.through_run (UnaryRegisterProgram.machine program)
    [input.map bitToSymbol]
    (UnaryFieldOutput.data [input.length,clock] 0 word (allocated input clock+spare+1) right)
    (UnaryFieldOutput.data (fields input clock) 0 word (spare+1) right) left a
    (by intro f hf s hs; have he := List.mem_singleton.mp hf; subst f
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide) ht
  refine ⟨k,?_,hr⟩
  simp only [MarkedFieldOutput.volume,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_map,List.length_cons,List.length_nil] at hk
  unfold runtime
  omega

theorem run_blank_tail (input word : BitString) (clock : Nat) (left : List Symbol) :
    ∃ k, k≤runtime input clock word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,layout input [input.length,clock] word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (layout input (fields input clock) word 0 left []) := by
  obtain ⟨k,hk,ht⟩ := run input word clock 0 left []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (blank_tail input [input.length,clock] word (allocated input clock+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (blank_tail input (fields input clock) word 1 left)⟩

def polynomial : Polynomial := Polynomial.add
  (Polynomial.compose (UnaryRegisterProgram.polynomial program) [2,1]) [4,2]
def workspacePolynomial : Polynomial := [12,5]

theorem bounds (input : BitString) (clock written limit : Nat) (hn : input.length+clock+written≤limit) :
    runtime input clock written≤polynomial.eval limit ∧ allocated input clock≤workspacePolynomial.eval limit := by
  have hp := (UnaryRegisterProgram.bounds program [input.length,clock] 0 written (2+limit) rfl
    (by simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]; omega)).1
  constructor
  · simp only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval_compose,Polynomial.eval,
      Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    omega
  · simp only [allocated,workspacePolynomial,Polynomial.eval]
    omega

def rawMachine := seq ParsedInstanceFields.rawMachine machine
def rawPolynomial : Polynomial := Polynomial.add ParsedInstanceFields.polynomial polynomial

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((M,input,clock),[])) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
      steps rawMachine (initConfig rawMachine raw) k = ⟨.halted .accept,actual⟩ ∧
        TapeEquiv actual (layout input (fields input clock) [] 0
          (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)) []) := by
  obtain ⟨a,ha,ht⟩ := ParsedInstanceFields.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,actual,hu,he⟩ := run_blank_tail input [] clock
    (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw))
  rw [input_layout] at hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedInstanceFields.rawMachine machine _ _ _ a b .accept ht hu
  have hs := (bounds input clock 0 raw.length (by
    have h := ParsedInstanceFields.parsed_size raw input clock M hp; omega)).1
  refine ⟨k,?_,actual,hr,he⟩
  simp only [List.length_nil] at hb
  simp only [rawPolynomial,Polynomial.eval_add]
  omega

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k =
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedInstanceFields.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedInstanceFields.rawMachine machine _ _ a ht
  exact ⟨k,by simp only [rawPolynomial,Polynomial.eval_add]; omega,hr⟩

theorem polynomial_time : polyTime rawMachine := by
  refine ⟨rawPolynomial,?_⟩
  intro raw
  have hrun : ∃ k, k≤rawPolynomial.eval raw.length ∧ (steps rawMachine (initConfig rawMachine raw) k).IsHalted := by
    cases hp : InstanceSyntax.parse raw with
    | none =>
        obtain ⟨k,hk,ht⟩ := raw_reject_run raw hp
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
    | some value =>
        obtain ⟨M,input,clock⟩ := value
        obtain ⟨k,hk,actual,ht,_⟩ := raw_parsed_run raw input clock M
          ((InstanceSyntax.parse_spec raw (M,input,clock)).mp hp)
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
  obtain ⟨k,hk,hh⟩ := hrun
  change (steps rawMachine (initConfig rawMachine raw) (rawPolynomial.eval raw.length)).IsHalted
  rw [show rawPolynomial.eval raw.length=k+(rawPolynomial.eval raw.length-k) by omega,
    steps_add,steps_of_halted hh]
  exact hh

end PNP.Intuitionistic.SATArithmetic.ParsedWindowRegisters
