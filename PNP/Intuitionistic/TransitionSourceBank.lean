import PNP.Intuitionistic.TransitionPositionSource

/-! Build the thirteen transition-source registers from the preserved twelve
position/metadata fields. All selections and repetition counts are fixed in
the compiled program; register values are read from unary tape fields. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionSourceBank

set_option maxRecDepth 10000

open PNP.Strings PNP.TM PNP.Complexity UnaryFieldOutput UnaryRegisterProgram
open TransitionPositionSource

def sources (r : Registers) := TransitionIndexSource.sources (sourceRegisters r)

def program : Program 12 :=
  .add ⟨0,by decide⟩ <| .save <|
  .add ⟨1,by decide⟩ <| .save <|
  .add ⟨2,by decide⟩ <| .save <|
  .add ⟨3,by decide⟩ <| .save <|
  .add ⟨4,by decide⟩ <| .save <|
  .add ⟨5,by decide⟩ <| .save <|
  .add ⟨7,by decide⟩ <| .save <|
  .add ⟨6,by decide⟩ <| .save <|
  .add ⟨8,by decide⟩ <| .save <|
  .add ⟨10,by decide⟩ <| .save <|
  .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <|
  .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <|
  .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <| .add ⟨7,by decide⟩ <|
  .add ⟨8,by decide⟩ <| .add ⟨8,by decide⟩ <| .add ⟨8,by decide⟩ <| .add ⟨9,by decide⟩ <| .save <|
  .add ⟨4,by decide⟩ <| .save <|
  .add ⟨11,by decide⟩ <| .save .done

def machine := UnaryRegisterProgram.machine program
def runtime (r : Registers) (written : Nat) := UnaryRegisterProgram.runtime program (outputFields r) 0 written
def space (r : Registers) := UnaryRegisterProgram.space program (outputFields r) 0
def polynomial := UnaryRegisterProgram.polynomial program

theorem eval_program (r : Registers) :
    eval program (outputFields r) 0 = (outputFields r ++ sources r,0) := by
  simp only [program,eval,UnaryFieldArithmetic.lookup,outputFields,fields,before,sources,
    TransitionIndexSource.sources,sourceRegisters,List.cons_append,List.nil_append,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    Nat.mul_succ,Nat.mul_zero,Nat.zero_add,Nat.add_assoc]

theorem space_eq (r : Registers) : space r=(sources r).sum+13 := by
  have hh := eval_measure program (outputFields r) 0
  rw [eval_program] at hh
  have hl : (sources r).length=13 := rfl
  simp only [List.sum_append_nat,List.length_append,hl] at hh
  change _ = (outputFields r).sum+(outputFields r).length+0+space r at hh
  omega

theorem run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (outputFields r) 0 word (space r+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (outputFields r ++ sources r) 0 word (spare+1) left right⟩ := by
  simpa only [eval_program] using UnaryRegisterProgram.run program (outputFields r) 0 word spare left right rfl

theorem run_capacity (r : Registers) (word : BitString) (cap : Nat) (left right : List Symbol)
    (h : space r+1 ≤ cap) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (outputFields r) 0 word cap left right⟩ k =
        ⟨.halted .accept,tape (outputFields r ++ sources r) 0 word (cap-space r) left right⟩ := by
  have he : space r+(cap-space r-1)+1=cap := by omega
  have hf : cap-space r-1+1=cap-space r := by omega
  simpa only [he,hf] using run r word (cap-space r-1) left right

theorem runtime_le (r : Registers) (written limit : Nat)
    (h : (outputFields r).sum+12+written ≤ limit) : runtime r written ≤ polynomial.eval limit := by
  exact (UnaryRegisterProgram.bounds program (outputFields r) 0 written limit rfl (by
    simpa only [show (outputFields r).length=12 from rfl,Nat.add_zero] using h)).1

theorem sources_sum_le (r : Registers) : (sources r).sum ≤ 13*(fields r).sum+1 := by
  have hn := nextHead_le r
  have hr : rightRoom r ≤ r.width := by dsimp [rightRoom]; omega
  simp only [sources,TransitionIndexSource.sources,sourceRegisters,fields,before,
    List.sum_append_nat,List.sum_cons,List.sum_nil,Nat.mul_add]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionSourceBank
