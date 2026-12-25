import PNP.Intuitionistic.TransitionSourceBank
import PNP.Intuitionistic.TransitionSourceCycle

/-! Generate one transition alternative from ten retained metadata/tableau
registers, then remove every temporary register. Both an emitted alternative
and a boundary skip accept with the original register bank restored. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionRegisterCycle

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems UnaryFieldOutput
open TransitionPositionSource

def generate : TM 3337 := through TransitionSourceCycle.machine 12
def cleanup : TM 519 := through (UnaryBankClear.machine 15) 10
def machine : TM 7976 := seq TransitionPositionSource.machine
  (seq TransitionSourceBank.machine (seq generate cleanup))
def bits (r : Registers) := TransitionSourceCycle.bits (sourceRegisters r)
def extraFields (r : Registers) := [nextHead r,rightRoom r] ++ TransitionSourceBank.sources r
def positionUsed (r : Registers) := nextHead r+rightRoom r+2
def space (r : Registers) := TransitionPositionSource.space r+TransitionSourceBank.space r+
  TransitionSourceCycle.space (sourceRegisters r)
def generateRuntime (r : Registers) (written : Nat) :=
  TransitionSourceCycle.runtime (sourceRegisters r) written+2*(outputFields r).sum+48
def cleanupRuntime (r : Registers) (written : Nat) :=
  UnaryBankClear.runtime (extraFields r) 0 written+2*(fields r).sum+40
def runtime (r : Registers) (written : Nat) := TransitionPositionSource.runtime r written+
  TransitionSourceBank.runtime r written+generateRuntime r written+cleanupRuntime r (written+(bits r).length)

theorem positionUsed_le (r : Registers) : positionUsed r ≤ TransitionPositionSource.space r := by
  have hn := nextHead_le r
  have hr : rightRoom r ≤ r.width := by dsimp [rightRoom]; omega
  dsimp [positionUsed,TransitionPositionSource.space]
  omega

theorem freed_eq (r : Registers) : UnaryBankClear.freed (extraFields r) 0 =
    positionUsed r+TransitionSourceBank.space r := by
  have hl : (TransitionSourceBank.sources r).length=13 := rfl
  rw [TransitionSourceBank.space_eq]
  simp only [UnaryBankClear.freed,extraFields,List.sum_append_nat,List.sum_cons,List.sum_nil,
    List.length_append,List.length_cons,List.length_nil,hl,positionUsed]
  omega

theorem bits_le_space (r : Registers) : (bits r).length ≤ TransitionSourceCycle.space (sourceRegisters r) := by
  change (TransitionPreparedSource.bits (sourceRegisters r)).length ≤ TransitionPreparedSource.space (sourceRegisters r)
  simp only [TransitionPreparedSource.space]
  omega

theorem generate_run (r : Registers) (word : BitString) (cap : Nat) (left right : List Symbol)
    (h : TransitionSourceCycle.space (sourceRegisters r)+1 ≤ cap) :
    ∃ k, k ≤ generateRuntime r word.length ∧
      steps generate ⟨.running generate.start,tape (outputFields r ++ TransitionSourceBank.sources r) 0 word cap left right⟩ k =
        ⟨.halted .accept,tape (outputFields r ++ TransitionSourceBank.sources r) 0
          (word ++ bits r) (cap-(bits r).length) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := TransitionSourceCycle.run_capacity (sourceRegisters r) word cap (frame (outputFields r) left) right h
  obtain ⟨k,hk,hr⟩ := through_fields_run TransitionSourceCycle.machine (outputFields r) (TransitionSourceBank.sources r) 0
    word (word ++ bits r) cap (cap-(bits r).length) left right a ht
  have hl : (outputFields r).length=12 := rfl
  exact ⟨k,by simp only [generateRuntime,hl] at *; omega,hr⟩

theorem cleanup_run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ cleanupRuntime r word.length ∧
      steps cleanup ⟨.running cleanup.start,
        tape (outputFields r ++ TransitionSourceBank.sources r) 0 word (spare+1) left right⟩ k =
        ⟨.halted .accept,tape (fields r) 0 word
          (spare+positionUsed r+TransitionSourceBank.space r+1) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := UnaryBankClear.run (extraFields r) 0 word spare (frame (fields r) left) right
  obtain ⟨k,hk,hr⟩ := through_transform_run (UnaryBankClear.machine 15) (fields r) (extraFields r) [] 0 0 word word
    (spare+1) (spare+UnaryBankClear.freed (extraFields r) 0+1) left right a ht
  have hl : (fields r).length=10 := rfl
  have hcap : spare+UnaryBankClear.freed (extraFields r) 0+1 =
      spare+positionUsed r+TransitionSourceBank.space r+1 := by rw [freed_eq]; omega
  have hbank : fields r ++ extraFields r = outputFields r ++ TransitionSourceBank.sources r := by
    simp only [extraFields,outputFields,List.append_assoc]
  rw [hcap,hbank,List.append_nil] at hr
  exact ⟨k,by simp only [cleanupRuntime,hl] at *; omega,hr⟩

theorem run_capacity (r : Registers) (word : BitString) (cap : Nat) (left right : List Symbol)
    (h : space r+1 ≤ cap) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (fields r) 0 word cap left right⟩ k =
        ⟨.halted .accept,tape (fields r) 0 (word ++ bits r) (cap-(bits r).length) left right⟩ := by
  have hp := positionUsed_le r
  have hb := bits_le_space r
  have h0 : TransitionPositionSource.space r+1 ≤ cap := by dsimp [space] at h; omega
  have h1 : TransitionSourceBank.space r+1 ≤ cap-positionUsed r := by dsimp [space] at h; omega
  have h2 : TransitionSourceCycle.space (sourceRegisters r)+1 ≤ cap-positionUsed r-TransitionSourceBank.space r := by
    dsimp [space] at h; omega
  let c3 := cap-positionUsed r-TransitionSourceBank.space r-(bits r).length
  have h3 : 1 ≤ c3 := by dsimp [c3]; omega
  have he : c3-1+1=c3 := by omega
  have hf : c3-1+positionUsed r+TransitionSourceBank.space r+1=cap-(bits r).length := by dsimp [c3]; omega
  obtain ⟨a,ha,hta⟩ := TransitionPositionSource.run_capacity r word cap left right h0
  obtain ⟨b,hbb,htb⟩ := TransitionSourceBank.run_capacity r word (cap-positionUsed r) left right h1
  obtain ⟨c,hc,htc⟩ := generate_run r word (cap-positionUsed r-TransitionSourceBank.space r) left right h2
  obtain ⟨d,hd,htd⟩ := cleanup_run r (word ++ bits r) (c3-1) left right
  rw [he,hf] at htd
  obtain ⟨cd,hcd,htcd⟩ := seq_bounded_runs generate cleanup _ _ _ c d .accept htc htd
  obtain ⟨bcd,hbcd,htbcd⟩ := seq_bounded_runs TransitionSourceBank.machine (seq generate cleanup) _ _ _ b cd .accept htb htcd
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs TransitionPositionSource.machine (seq TransitionSourceBank.machine (seq generate cleanup))
    _ _ _ a bcd .accept hta htbcd
  exact ⟨k,by simp only [runtime,List.length_append] at *; omega,ht⟩

theorem run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (fields r) 0 word (space r+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (fields r) 0 (word ++ bits r) (space r+spare+1-(bits r).length) left right⟩ :=
  run_capacity r word (space r+spare+1) left right (by omega)

def polynomial : Polynomial := Polynomial.add TransitionPositionSource.polynomial
  (Polynomial.add (Polynomial.compose TransitionSourceBank.polynomial [3,2])
    (Polynomial.add (Polynomial.add (Polynomial.compose TransitionSourceCycle.polynomial [14,13]) [50,4])
      (Polynomial.add (Polynomial.compose (UnaryBankClear.polynomial 15) [54,131]) [40,2])))
def spacePolynomial : Polynomial := [310,248]

theorem bounds (r : Registers) (written limit : Nat) (h : (fields r).sum+10+written ≤ limit) :
    runtime r written ≤ polynomial.eval limit ∧ space r ≤ spacePolynomial.eval limit := by
  have hn := nextHead_le r
  have hr : rightRoom r ≤ r.width := by dsimp [rightRoom]; omega
  have hv : r.head+r.width ≤ (fields r).sum := by
    simp only [fields,before,List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have ho : (outputFields r).sum ≤ 2*(fields r).sum+1 := by
    simp only [outputFields,List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have hs := TransitionSourceBank.sources_sum_le r
  have hx : (extraFields r).sum ≤ 14*(fields r).sum+2 := by
    simp only [extraFields,List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have hl : (extraFields r).length=15 := rfl
  have hbits := TransitionPreparedSource.bits_length_le (sourceRegisters r)
  change (bits r).length ≤ 9*(TransitionSourceBank.sources r).sum+28 at hbits
  obtain ⟨ha,hpa⟩ := TransitionPositionSource.bounds r written limit h
  have hb := TransitionSourceBank.runtime_le r written (2*limit+3) (by omega)
  obtain ⟨hc,hpc⟩ := TransitionSourceCycle.bounds (sourceRegisters r) written (13*limit+14) (by
    change (TransitionSourceBank.sources r).sum+13+written ≤ 13*limit+14; omega)
  have hd := UnaryBankClear.runtime_le (extraFields r) 0 (written+(bits r).length) (131*limit+54) (by rw [hl]; omega)
  constructor
  · rw [hl] at hd
    simp only [runtime,generateRuntime,cleanupRuntime,polynomial,Polynomial.eval_add,Polynomial.eval_compose,
      Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_comm limit 2,Nat.mul_comm limit 4,
      Nat.mul_comm limit 13,Nat.mul_comm limit 131]
    have h2 : 3+2*limit=2*limit+3 := by omega
    have h13 : 14+13*limit=13*limit+14 := by omega
    have h131 : 54+131*limit=131*limit+54 := by omega
    rw [h2,h13,h131]
    omega
  · have hsb : TransitionSourceBank.space r ≤ 13*limit+14 := by rw [TransitionSourceBank.space_eq]; omega
    simp only [TransitionPositionSource.spacePolynomial,TransitionSourceCycle.spacePolynomial,
      TransitionPreparedSource.spacePolynomial,Polynomial.eval] at hpa hpc
    simp only [space,spacePolynomial,Polynomial.eval]
    omega

theorem run_blank_tail (r : Registers) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape (fields r) 0 word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (tape (fields r) 0 (word ++ bits r) 0 left []) := by
  obtain ⟨k,hk,ht⟩ := run r word 0 left []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine (tape_blank_tail (fields r) 0 word (space r+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ left)⟩

theorem source_cons (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (rest : LocalConstraints.Constraint) :
    bits (ofTransition old next width q head s tr) ++ CNFEncoding.clauses rest =
      CNFEncoding.clauses ((([tr].filter (fun t => TableauStep.fits width head t.move)).map
        (TableauStep.term old next width q head s)) ++ rest) := by
  rw [bits,sourceRegisters_transition]
  exact TransitionSourceCycle.source_cons old next width q head s tr rest

end PNP.Intuitionistic.SATArithmetic.TransitionRegisterCycle
