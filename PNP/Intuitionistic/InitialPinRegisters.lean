import PNP.Intuitionistic.ParsedMachineRegisters
import PNP.Intuitionistic.InitialPinSource
import PNP.TM.UnaryFieldSubtract

/-! Prepare the five initial-pin counts from the retained eight-field bank.
The last count stays in the accumulator: a binary copy into the output then
lies immediately after all five counts, without an intervening empty field.
Every numeric value is read from tape by fixed arithmetic machines. -/
namespace PNP.Intuitionistic.SATArithmetic.InitialPinRegisters

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity UnaryFieldOutput

abbrev original := ParsedMachineRegisters.fields

def first : UnaryRegisterProgram.Program 8 :=
  .add ⟨7,by decide⟩ <| .save <| .add ⟨6,by decide⟩ <| .offset 1 .done
def last : UnaryRegisterProgram.Program 9 :=
  .save <| .add ⟨3,by decide⟩ <| .save <| .add ⟨4,by decide⟩ <| .save <|
  .add ⟨5,by decide⟩ .done

def middle (states start : Nat) (input : BitString) (clock : Nat) : List Nat :=
  original states start input clock++[start]
def fields (states start : Nat) (input : BitString) (clock : Nat) : List Nat :=
  original states start input clock++[start,states+1-start,clock+2,input.length+clock+1]
def counts (states start : Nat) (input : BitString) (clock : Nat) : List Nat :=
  [start,states+1-start,clock+2,input.length+clock+1,clock+1]

def subtract := UnaryFieldSubtract.access 9 ⟨7,by decide⟩
def finish := seq subtract (UnaryRegisterProgram.machine last)
def machine := seq (UnaryRegisterProgram.machine first) finish

def space (states start : Nat) (input : BitString) (clock : Nat) : Nat :=
  start+states+input.length+3*clock+9
def runtime (states start : Nat) (input : BitString) (clock written : Nat) : Nat :=
  UnaryRegisterProgram.runtime first (original states start input clock) 0 written+
  UnaryFieldSubtract.accessRuntime (middle states start input clock) 7 (states+1) written+
  UnaryRegisterProgram.runtime last (middle states start input clock) (states+1-start) written

theorem eval_first (states start : Nat) (input : BitString) (clock : Nat) :
    UnaryRegisterProgram.eval first (original states start input clock) 0=
      (middle states start input clock,states+1) := by
  simp only [first,UnaryRegisterProgram.eval,UnaryFieldArithmetic.lookup,original,
    ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,middle,
    List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Nat.zero_add]

theorem eval_last (states start : Nat) (input : BitString) (clock : Nat) :
    UnaryRegisterProgram.eval last (middle states start input clock) (states+1-start)=
      (fields states start input clock,clock+1) := by
  simp only [last,UnaryRegisterProgram.eval,UnaryFieldArithmetic.lookup,fields,middle,original,
    ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
    List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Nat.zero_add]

theorem first_space (states start : Nat) (input : BitString) (clock : Nat) :
    UnaryRegisterProgram.space first (original states start input clock) 0=start+states+2 := by
  simp only [first,UnaryRegisterProgram.space,UnaryFieldArithmetic.lookup,original,
    ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
    List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Nat.zero_add]
  omega

theorem last_space (states start : Nat) (input : BitString) (clock : Nat) :
    UnaryRegisterProgram.space last (middle states start input clock) (states+1-start)=
      input.length+3*clock+7 := by
  simp only [last,UnaryRegisterProgram.space,UnaryFieldArithmetic.lookup,middle,original,
    ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
    List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Nat.zero_add]
  omega

theorem fields_counts (states start : Nat) (input : BitString) (clock : Nat) :
    fields states start input clock++[clock+1]=original states start input clock++counts states start input clock := by
  simp only [fields,counts,List.append_assoc,List.cons_append,List.nil_append]

theorem counts_source (M : EffNTM n) (input : BitString) (clock : Nat) :
    counts n M.start.val input clock=InitialPinSource.fields M input clock := rfl

theorem run (states start : Nat) (input word : BitString) (clock spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime states start input clock word.length ∧
      steps machine ⟨.running machine.start,tape (original states start input clock) 0 word
        (space states start input clock+spare+1) left right⟩ k=
          ⟨.halted .accept,tape (fields states start input clock) (clock+1) word
            (spare+min (states+1) start+1) left right⟩ := by
  let tailSpace := input.length+3*clock+7
  obtain ⟨a,ha,ht⟩ := UnaryRegisterProgram.run first (original states start input clock) 0 word
    (tailSpace+spare) left right rfl
  rw [eval_first,first_space] at ht
  obtain ⟨b,hb,hu⟩ := UnaryFieldSubtract.access_run (n:=9) (middle states start input clock) ⟨7,by decide⟩
    (states+1) word (tailSpace+spare) left right rfl
  have hl : UnaryFieldArithmetic.lookup (middle states start input clock) 7=start := rfl
  rw [hl] at hu
  change b≤UnaryFieldSubtract.accessRuntime (middle states start input clock) 7 (states+1) word.length at hb
  obtain ⟨c,hc,hv⟩ := UnaryRegisterProgram.run last (middle states start input clock) (states+1-start)
    word (spare+min (states+1) start) left right rfl
  rw [eval_last,last_space] at hv
  have he : tailSpace+spare+min (states+1) start+1=
      input.length+3*clock+7+(spare+min (states+1) start)+1 := by dsimp [tailSpace]; omega
  rw [he] at hu
  obtain ⟨d,hd,hw⟩ := seq_bounded_runs subtract (UnaryRegisterProgram.machine last) _ _ _ b c .accept hu hv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (UnaryRegisterProgram.machine first) finish _ _ _ a d .accept ht hw
  refine ⟨k,by dsimp [runtime] at *; omega,?_⟩
  have hs : start+states+2+(tailSpace+spare)+1=space states start input clock+spare+1 := by
    dsimp [tailSpace,space]; omega
  simpa only [hs] using hr

theorem capacity_conservation (states start : Nat) (input : BitString) (clock : Nat) :
    (counts states start input clock).sum+4+min (states+1) start=space states start input clock := by
  simp only [counts,space,List.sum_cons,List.sum_nil]
  omega

def polynomial : Polynomial := Polynomial.add (UnaryRegisterProgram.polynomial first)
  (Polynomial.compose (Polynomial.add UnaryFieldSubtract.polynomial (UnaryRegisterProgram.polynomial last)) [2,3])
def spacePolynomial : Polynomial := [9,3]

theorem bounds (states start : Nat) (input : BitString) (clock written limit : Nat)
    (h : (original states start input clock).sum+8+written≤limit) :
    runtime states start input clock written≤polynomial.eval limit ∧
      space states start input clock≤spacePolynomial.eval limit := by
  have hs : states+start+input.length+clock≤(original states start input clock).sum := by
    simp only [original,ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
      List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have hm : (middle states start input clock).sum=(original states start input clock).sum+start := by
    simp only [middle,List.sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero]
  have ha := (UnaryRegisterProgram.bounds first (original states start input clock) 0 written limit rfl
    (by change (original states start input clock).sum+8+0+written≤limit; omega)).1
  have hb := UnaryFieldSubtract.accessRuntime_le (middle states start input clock) 7 (states+1) written (2+3*limit)
    (by change 7<9; decide) (by rw [hm]; change _+9+_+_≤_; omega)
  have hc := (UnaryRegisterProgram.bounds last (middle states start input clock) (states+1-start) written
    (2+3*limit) rfl (by rw [hm]; change _+9+_+_≤_; omega)).1
  constructor
  · simp only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval_compose,Polynomial.eval,
      Nat.mul_zero,Nat.add_zero,Nat.mul_comm limit 3]
    omega
  · simp only [space,spacePolynomial,Polynomial.eval]
    omega

theorem run_blank_tail (states start : Nat) (input word : BitString) (clock : Nat) (left : List Symbol) :
    ∃ k, k≤runtime states start input clock word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape (original states start input clock) 0 word 0 left []⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (fields states start input clock) (clock+1) word 0 left []) := by
  obtain ⟨k,hk,ht⟩ := run states start input word clock 0 left []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (tape_blank_tail (original states start input clock) 0 word (space states start input clock+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ left)⟩

end PNP.Intuitionistic.SATArithmetic.InitialPinRegisters
