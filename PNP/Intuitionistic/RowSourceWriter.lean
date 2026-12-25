import PNP.Intuitionistic.CellFieldSource
import PNP.Intuitionistic.RowFieldPrepare

/-! A fixed machine emits every validity constraint of one tableau row:
the state field, the positive-width head field, and all four-symbol cells.
Widths and variable bases are tape data. The output is the existing system
source syntax, with its final terminator supplied by the enclosing writer. -/

namespace PNP.Intuitionistic.SATArithmetic.RowSourceWriter

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

def prepareCells : TM 382 := seq RowFieldPrepare.cell CellFieldSource.machine
def writeHead : TM 643 := seq OneHotSourceStep.machine prepareCells
def prepareHead : TM 754 := seq RowFieldPrepare.head writeHead
def returnWidth : TM 756 := seq outward prepareHead
def writeState : TM 1017 := seq OneHotSourceStep.machine returnWidth
def machine : TM 1019 := seq inward writeState

def stateBits (base states : Nat) : BitString := OneHotSourceWriter.bits (states + 1) base
def headBits (base states remaining : Nat) : BitString :=
  OneHotSourceWriter.bits remaining (TableauRow.headBase base states)
def cellStart (base states remaining : Nat) : Nat := TableauRow.headBase base states + (remaining + 1)
def bits (base states remaining : Nat) : BitString :=
  stateBits base states ++ headBits base states remaining ++ CellFieldSource.bits (cellStart base states remaining) (remaining + 1)

theorem source_eq (base states remaining : Nat) (rest : LocalConstraints.System) :
    bits base states remaining ++ SystemWriter.source rest =
      SystemWriter.source (TableauRow.constraints base states (remaining + 1) ++ rest) := by
  simp only [bits, stateBits, headBits, cellStart, List.append_assoc]
  rw [CellFieldSource.row_cells_source, OneHotSourceWriter.source_cons, OneHotSourceWriter.source_cons]
  rfl

def space (base states remaining : Nat) : Nat :=
  OneHotSourceStep.space (states + 1) base + (remaining + 1) +
  OneHotSourceStep.space remaining (TableauRow.headBase base states) + 3 +
  CellFieldSource.space (cellStart base states remaining) (remaining + 1)

def freed (states remaining : Nat) : Nat :=
  OneHotFieldWriter.freed 0 (states + 1) + states + 2 +
  OneHotFieldWriter.freed 0 remaining + remaining + 16 * (remaining + 1)

def runtime (base states remaining written : Nat) : Nat :=
  2 * (remaining + 1) + 4 + OneHotSourceStep.runtime (states + 1) base written +
  RowFieldPrepare.headRuntime remaining (states + 1) (TableauRow.headBase base states)
    (written + (stateBits base states).length) +
  OneHotSourceStep.runtime remaining (TableauRow.headBase base states)
    (written + (stateBits base states).length) +
  RowFieldPrepare.cellRuntime (remaining + 1) remaining (cellStart base states remaining)
    (written + (stateBits base states).length + (headBits base states remaining).length) +
  CellFieldSource.runtime (cellStart base states remaining) (remaining + 1)
    (written + (stateBits base states).length + (headBits base states remaining).length)

theorem run (base states remaining : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base states remaining word.length ∧
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape (remaining + 1) 0 (states + 1) base word
          (space base states remaining + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape 0 3 (TableauRow.endBase base states (remaining + 1))
          (word ++ bits base states remaining) (spare + freed states remaining + 1)
          (innerFrame (remaining + 1) left) right⟩ := by
  let width := remaining + 1
  let hbase := TableauRow.headBase base states
  let cbase := cellStart base states remaining
  let frame := innerFrame width left
  let first := word ++ stateBits base states
  let second := first ++ headBits base states remaining
  let stateFree := OneHotFieldWriter.freed 0 (states + 1)
  let headFree := OneHotFieldWriter.freed 0 remaining
  let cellSpace := CellFieldSource.space cbase width
  let headSpace := OneHotSourceStep.space remaining hbase
  let stateSpare := width + headSpace + 3 + cellSpace + spare
  let headPrepareSpare := headSpace + 3 + cellSpace + spare + stateFree
  let headSpare := 3 + cellSpace + spare + stateFree + states + 2
  let cellPrepareSpare := cellSpace + spare + stateFree + states + 2 + headFree
  let cellSpare := spare + stateFree + states + 2 + headFree + remaining
  obtain ⟨a, ha, ht⟩ := CellFieldSource.row_cells_run base states width second cellSpare left right
  obtain ⟨b, hb, hu⟩ := RowFieldPrepare.cell_run width remaining cbase second cellPrepareSpare left right
  have hcellCap : cellPrepareSpare + remaining + 1 = cellSpace + cellSpare + 1 := by
    simp only [cellPrepareSpare, cellSpare]; omega
  rw [hcellCap] at hu
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs RowFieldPrepare.cell CellFieldSource.machine _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := OneHotSourceStep.run remaining hbase first headSpare frame right
  have hcellBase : hbase + remaining + 1 = cbase := by simp only [hbase, cbase, cellStart]; omega
  have hheadCap : headSpare + OneHotFieldWriter.freed 0 remaining + 1 = 3 + cellPrepareSpare + 1 := by
    simp only [headSpare, cellPrepareSpare, headFree]; omega
  rw [hcellBase, hheadCap] at hw
  obtain ⟨e, he, hx⟩ := seq_bounded_runs OneHotSourceStep.machine prepareCells _ _ _ d c .accept hw hv
  obtain ⟨f, hf, hy⟩ := RowFieldPrepare.head_run remaining (states + 1) hbase first headPrepareSpare left right
  have hprepareCap : headPrepareSpare + (states + 1) + 2 = headSpace + headSpare + 1 := by
    simp only [headPrepareSpare, headSpare]; omega
  rw [hprepareCap] at hy
  obtain ⟨g, hg, hz⟩ := seq_bounded_runs RowFieldPrepare.head writeHead _ _ _ f e .accept hy hx
  let midCap := stateSpare + stateFree + 1
  have hmidCap : remaining + 1 + headPrepareSpare + 1 = midCap := by
    simp only [midCap, headPrepareSpare, stateSpare, width]; omega
  rw [hmidCap] at hz
  obtain ⟨i, hi, hiRun⟩ := seq_bounded_runs outward prepareHead _ _ _ (width + 2) g .accept
    (FramedSourceLoop.outward_run width (RemoteAdd.suffix 0 [] 0 (RemoteAdd.suffix (states + 1) [] 0
      (RemoteAdd.suffix hbase first midCap right))) left) hz
  obtain ⟨j, hj, hjRun⟩ := OneHotSourceStep.run (states + 1) base word stateSpare frame right
  have hheadBase : base + (states + 1) + 1 = hbase := by simp only [hbase, TableauRow.headBase]; omega
  rw [hheadBase] at hjRun
  obtain ⟨m, hm, hmRun⟩ := seq_bounded_runs OneHotSourceStep.machine returnWidth _ _ _ j i .accept hjRun hiRun
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward writeState _ _ _ (width + 2) m .accept
    (FramedSourceLoop.inward_run width (RemoteAdd.suffix 0 [] 0 (RemoteAdd.suffix (states + 1) [] 0
      (RemoteAdd.suffix base word (OneHotSourceStep.space (states + 1) base + stateSpare + 1) right))) left) hmRun
  refine ⟨k, ?_, ?_⟩
  · simp only [first, second, List.length_append] at ha hb hd hf
    simp only [runtime, width, hbase, cbase, cellStart] at *
    omega
  · have hinput : OneHotSourceStep.space (states + 1) base + stateSpare + 1 =
        space base states remaining + spare + 1 := by
      simp only [space, stateSpare, width, headSpace, cellSpace, hbase, cbase]; omega
    have houtput : cellSpare + 16 * width + 1 = spare + freed states remaining + 1 := by
      simp only [cellSpare, width, freed, stateFree, headFree]; omega
    rw [hinput, houtput] at hr
    simpa only [machine, width, second, first, bits, cellStart, List.append_assoc] using hr

def sizePolynomial : Polynomial := Polynomial.add
  (Polynomial.scalarMul 2 (Polynomial.compose OneHotFieldWriter.sizePolynomial [2, 1])) [16, 4]

theorem sizePolynomial_eval (n : Nat) :
    sizePolynomial.eval n = 2 * OneHotFieldWriter.sizePolynomial.eval (n + 2) + 4 * n + 16 := by
  simp [sizePolynomial, Polynomial.eval_add, Polynomial.eval_scalarMul, Polynomial.eval_compose,
    Polynomial.eval, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, Nat.add_assoc]

def iterationPolynomial : Polynomial := Polynomial.add (Polynomial.scalarMul 2 OneHotSourceStep.polynomial)
  (Polynomial.add RowFieldPrepare.headPolynomial (Polynomial.add RowFieldPrepare.cellPolynomial
    (Polynomial.add CellFieldSource.polynomial [4, 2])))
def polynomial : Polynomial := Polynomial.compose iterationPolynomial sizePolynomial

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = 2 * OneHotSourceStep.polynomial.eval (sizePolynomial.eval n) +
      RowFieldPrepare.headPolynomial.eval (sizePolynomial.eval n) +
      RowFieldPrepare.cellPolynomial.eval (sizePolynomial.eval n) +
      CellFieldSource.polynomial.eval (sizePolynomial.eval n) + 2 * sizePolynomial.eval n + 4 := by
  simp [polynomial, iterationPolynomial, Polynomial.eval_compose, Polynomial.eval_add,
    Polynomial.eval_scalarMul, Polynomial.eval, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem runtime_le (base states remaining written n : Nat) (h : base + states + remaining + written + 1 ≤ n) :
    runtime base states remaining written ≤ polynomial.eval n := by
  have hs := OneHotSourceWriter.bits_length_le (states + 1) base (n + 2) (by omega)
  have hh := OneHotSourceWriter.bits_length_le remaining (TableauRow.headBase base states) (n + 2)
    (by simp only [TableauRow.headBase]; omega)
  have hsize := sizePolynomial_eval n
  have ha := OneHotSourceStep.runtime_le (states + 1) base written (sizePolynomial.eval n) (by omega)
  have hb := RowFieldPrepare.headRuntime_le remaining (states + 1) (TableauRow.headBase base states)
    (written + (stateBits base states).length) (sizePolynomial.eval n)
    (by simp only [stateBits, TableauRow.headBase] at *; omega)
  have hc := OneHotSourceStep.runtime_le remaining (TableauRow.headBase base states)
    (written + (stateBits base states).length) (sizePolynomial.eval n)
    (by simp only [stateBits, TableauRow.headBase] at *; omega)
  have hd := RowFieldPrepare.cellRuntime_le (remaining + 1) remaining (cellStart base states remaining)
    (written + (stateBits base states).length + (headBits base states remaining).length) (sizePolynomial.eval n)
    (by simp only [stateBits, headBits, cellStart, TableauRow.headBase] at *; omega)
  have he := CellFieldSource.runtime_le (cellStart base states remaining) (remaining + 1)
    (written + (stateBits base states).length + (headBits base states remaining).length) (sizePolynomial.eval n)
    (by simp only [stateBits, headBits, cellStart, TableauRow.headBase] at *; omega)
  rw [runtime, polynomial_eval]
  omega

def outputPolynomial : Polynomial := Polynomial.add sizePolynomial
  (Polynomial.compose CellFieldSource.sizePolynomial sizePolynomial)

theorem bits_length_le (base states remaining n : Nat) (h : base + states + remaining + 1 ≤ n) :
    (bits base states remaining).length ≤ outputPolynomial.eval n := by
  have hs := OneHotSourceWriter.bits_length_le (states + 1) base (n + 2) (by omega)
  have hh := OneHotSourceWriter.bits_length_le remaining (TableauRow.headBase base states) (n + 2)
    (by simp only [TableauRow.headBase]; omega)
  have hsize := sizePolynomial_eval n
  have hc := CellFieldSource.measure_le (cellStart base states remaining) (remaining + 1) 0 (sizePolynomial.eval n)
    (by simp only [cellStart, TableauRow.headBase]; omega)
  simp only [CellFieldSource.measure] at hc
  simp only [bits, stateBits, headBits, List.length_append, outputPolynomial,
    Polynomial.eval_add, Polynomial.eval_compose]
  omega

theorem freed_eq (states remaining : Nat) :
    freed states remaining = (states + 2) * (states + 2) + (states + 2) +
      (remaining + 1) * (remaining + 1) + remaining + 16 * (remaining + 1) := by
  simp only [freed, OneHotFieldWriter.freed_eq, Nat.zero_add]
  rw [show states + 1 + 1 = states + 2 by omega]
  omega

theorem space_eq (base states remaining : Nat) :
    space base states remaining = (bits base states remaining).length +
      OneHotFieldWriter.freed 0 (states + 1) + OneHotFieldWriter.freed 0 remaining +
      states + 2 + 22 * (remaining + 1) + 3 := by
  simp only [space, OneHotSourceStep.space_eq, CellFieldSource.space, bits,
    stateBits, headBits, List.length_append]
  omega

theorem run_blank_tail (base states remaining : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base states remaining word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape (remaining + 1) 0 (states + 1) base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape 0 3 (TableauRow.endBase base states (remaining + 1))
          (word ++ bits base states remaining) 0 (innerFrame (remaining + 1) left) []) := by
  obtain ⟨k, hk, ht⟩ := run base states remaining word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteMultiply.input_blank_tail _ _ _ _ _ (space base states remaining + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.RowSourceWriter
