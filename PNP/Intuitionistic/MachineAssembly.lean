import PNP.Intuitionistic.MachineRuns
import PNP.Intuitionistic.PackedCourse

/-! Compilation of finite three-symbol transition tables to the frozen
arithmetic machine codes. This module constructs codes and proves validity;
it does not assume a compiler correctness predicate. -/
namespace PNP.Intuitionistic.SATArithmetic

structure Instruction (n : Nat) where
  next : Fin (n + 2)
  write : Fin 3
  direction : Fin 3
  deriving DecidableEq, Repr

/-- There are n running states, numbered 2,...,n+1. Rows are ordered
by running-state index, then by read symbol 0,1,2. -/
structure Program (n : Nat) where
  start : Fin n
  transition : Fin (3 * n) → Instruction n

def Instruction.code {n : Nat} (a : Instruction n) : Nat :=
  rowCode a.next.val a.write.val a.direction.val

theorem Instruction.code_lt {n : Nat} (a : Instruction n) :
    a.code < 2 ^ rowWidth n := by
  have hq := a.next.isLt
  have hw := a.write.isLt
  have hd := a.direction.isLt
  have hp := lt_two_pow_bitLength (n + 2)
  have hh : a.code < 16 * (n + 2) := by unfold Instruction.code rowCode; omega
  have he : 16 * 2 ^ bitLength (n + 2) = 2 ^ rowWidth n := by
    simp [rowWidth, Nat.pow_add, Nat.mul_comm]
  rw [← he]
  exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left 16 (Nat.le_of_lt hp))

def Program.row {n : Nat} (p : Program n) (i : Nat) : Nat :=
  if h : i < 3 * n then (p.transition ⟨i, h⟩).code else 1

def Program.table {n : Nat} (p : Program n) : Nat :=
  packCourse (2 ^ rowWidth n) p.row (3 * n + 1)

def Program.code {n : Nat} (p : Program n) : Nat :=
  pairCode n (pairCode (p.start.val + 2) p.table)

theorem Program.states_pos {n : Nat} (p : Program n) : 1 ≤ n := by
  have := p.start.isLt
  omega

theorem Program.row_lt {n : Nat} (p : Program n) (i : Nat) : p.row i < 2 ^ rowWidth n := by
  unfold Program.row
  split
  · exact Instruction.code_lt _
  · have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ rowWidth n by unfold rowWidth; omega)
    simp only [Nat.pow_one] at h
    omega

theorem Program.table_length {n : Nat} (p : Program n) :
    bitLength p.table = 3 * n * rowWidth n + 1 := by
  have hlast : p.row (3 * n) = 1 := by simp [Program.row]
  have he : p.table = packCourse (2 ^ rowWidth n) p.row (3 * n) + 2 ^ (3 * n * rowWidth n) := by
    rw [Program.table, packCourse_last, hlast, Nat.mul_one, ← Nat.pow_mul, Nat.mul_comm (rowWidth n)]
  have hlow : 2 ^ (3 * n * rowWidth n) ≤ p.table := by rw [he]; omega
  have hpack := packCourse_lt (2 ^ rowWidth n) p.row (3 * n) (fun i _ => p.row_lt i)
  rw [← Nat.pow_mul, Nat.mul_comm (rowWidth n)] at hpack
  have hu : p.table < 2 ^ (3 * n * rowWidth n + 1) := by rw [he, Nat.pow_succ]; omega
  have hl := bitLength_mono hlow
  rw [bitLength_two_pow] at hl
  have hh := bitLength_le_of_lt_pow hu
  omega

theorem Program.header {n : Nat} (p : Program n) : Header p.code n (p.start.val + 2) p.table := by
  have hs := p.start.isLt
  exact ⟨rfl, p.states_pos, by omega, by omega, p.table_length⟩

theorem Program.table_field {n : Nat} (p : Program n) (i : Fin (3 * n)) :
    tableField p.table n i.val = (p.transition i).code := by
  have h := packCourse_digit (2 ^ rowWidth n) (Nat.two_pow_pos _) p.row (3 * n + 1) i.val
    (fun j _ => p.row_lt j) (by have := i.isLt; omega)
  simp only [← Nat.pow_mul, Nat.mul_comm (rowWidth n) i.val] at h
  change tableField p.table n i.val = p.row i.val at h
  simpa only [Program.row, dif_pos i.isLt] using h

theorem Program.valid {n : Nat} (p : Program n) : ValidMachine p.code := by
  refine ⟨n, p.start.val + 2, p.table, p.header, ?_⟩
  intro i hi
  have hn := p.states_pos
  have hf := packCourse_field (rowWidth n) (3 * n) (by omega) p.row
    (fun j _ => p.row_lt j) (by simp [Program.row]) i (by omega) (fun _ => 0)
  rw [field_truth] at hf
  simp only [ATerm.eval] at hf
  let a := p.transition ⟨i, hi⟩
  have hq := a.next.isLt
  have hw := a.write.isLt
  have hd := a.direction.isLt
  exact ⟨hf.1, hf.2.1, a.next.val, a.write.val, a.direction.val,
    by omega, by omega, by omega, p.table_field ⟨i, hi⟩⟩

theorem Program.arithmetic_valid {n : Nat} (p : Program n) (ρ : NEnv) :
    (machineValid (.num p.code)).truth ρ := (machineValid_truth _ _).mpr p.valid

end PNP.Intuitionistic.SATArithmetic
