import PNP.TM.RemoteOuterLoad
import PNP.TM.Repeat

/-! Prepare the changing field-width counters in a tableau row. The source
window width survives in an outer field; the base and accumulated binary
source survive every count replacement. -/

namespace PNP.Intuitionistic.SATArithmetic.RowFieldPrepare

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.TM.Tape

def decrement : TM 33 := seq FramedOuterDecrement.machine outward
def enterHead : TM 35 := seq inward decrement
def head : TM 111 := seq RemoteOuterLoad.machine enterHead

def headRuntime (remaining old base written : Nat) : Nat :=
  RemoteOuterLoad.runtime (remaining + 1) 0 old base written + 2 * remaining + 4 * base + 4 * written + 21

theorem head_run (remaining old base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ headRuntime remaining old base word.length ∧
      steps head ⟨.running head.start,
        RemoteMultiply.inputTape (remaining + 1) 0 old base word (remaining + 1 + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape 0 remaining base word (spare + old + 2)
          (innerFrame (remaining + 1) left) right⟩ := by
  let frame := innerFrame (remaining + 1) left
  obtain ⟨a, ha, ht⟩ := FramedOuterDecrement.run_succ remaining base word (spare + old) (innerFrame 0 frame) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedOuterDecrement.machine outward _ _ _ a 2 .accept ht
    (RemoteAdd.outward_run 0 remaining base word (spare + old + 2) frame right)
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs inward decrement _ _ _ 2 b .accept
    (RemoteAdd.inward_run 0 (remaining + 1) base word (spare + old + 1) frame right) hu
  obtain ⟨d, hd, hw⟩ := RemoteOuterLoad.run (remaining + 1) 0 old base word spare left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs RemoteOuterLoad.machine enterHead _ _ _ d c .accept hw hv
  exact ⟨k, by simp only [headRuntime]; omega, hr⟩

def headPolynomial : Polynomial := Polynomial.add RemoteOuterLoad.polynomial [21, 4]

theorem headRuntime_le (remaining old base written n : Nat) (h : remaining + old + base + written + 1 ≤ n) :
    headRuntime remaining old base written ≤ headPolynomial.eval n := by
  have hr := RemoteOuterLoad.runtime_le (remaining + 1) 0 old base written n (by omega)
  simp only [headRuntime, headPolynomial, Polynomial.eval_add, Polynomial.eval]
  omega

/-- Three is fixed by the four-symbol tape alphabet. -/
def fill : TM 76 := Repeat.machine FramedOuterIncrement.machine 3

theorem fill_run (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 12 * base + 12 * word.length + 49 ∧
      steps fill ⟨.running fill.start, FramedFor.inputTape 0 base word (spare + 3) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape 3 base word spare left right⟩ := by
  have hlast : steps (Repeat.machine FramedOuterIncrement.machine 0)
      ⟨.running (Repeat.machine FramedOuterIncrement.machine 0).start, FramedFor.inputTape 3 base word spare left right⟩ 1 =
      ⟨.halted .accept, FramedFor.inputTape 3 base word spare left right⟩ := rfl
  obtain ⟨a, ha, ht⟩ := FramedOuterIncrement.run 2 base word spare left right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedOuterIncrement.machine (Repeat.machine FramedOuterIncrement.machine 0)
    _ _ _ a 1 .accept ht hlast
  obtain ⟨c, hc, hv⟩ := FramedOuterIncrement.run 1 base word (spare + 1) left right
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs FramedOuterIncrement.machine (Repeat.machine FramedOuterIncrement.machine 1)
    _ _ _ c b .accept hv hu
  obtain ⟨e, he, hx⟩ := FramedOuterIncrement.run 0 base word (spare + 2) left right
  have hcap : spare + 2 + 1 = spare + 3 := by omega
  rw [hcap] at hx
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs FramedOuterIncrement.machine (Repeat.machine FramedOuterIncrement.machine 2)
    _ _ _ e d .accept hx hw
  exact ⟨k, by simp only [FramedOuterIncrement.runtime] at ha hc he; omega, hr⟩

def leaveCell : TM 4 := seq outward outward
def fillCell : TM 80 := seq fill leaveCell
def resetCell : TM 114 := seq FramedOuterReset.machine fillCell
def cell : TM 116 := seq inward resetCell

def cellRuntime (width old base written : Nat) : Nat :=
  FramedOuterReset.runtime old base written + width + 12 * base + 12 * written + 55

theorem cell_run (width old base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ cellRuntime width old base word.length ∧
      steps cell ⟨.running cell.start,
        RemoteAdd.inputTape 0 old base word (3 + spare + 1) (innerFrame width left) right⟩ k =
        ⟨.halted .accept, RemoteMultiply.inputTape width 0 3 base word (spare + old + 1) left right⟩ := by
  let frame := innerFrame width left
  let cap := spare + old + 1
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs outward outward _ _ _ 2 (width + 2) .accept
    (RemoteAdd.outward_run 0 3 base word cap frame right)
    (FramedSourceLoop.outward_run width (RemoteAdd.suffix 0 [] 0 (RemoteAdd.suffix 3 [] 0
      (RemoteAdd.suffix base word cap right))) left)
  obtain ⟨b, hb, hu⟩ := fill_run base word cap (innerFrame 0 frame) right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs fill leaveCell _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := FramedOuterReset.run old base word (3 + spare) (innerFrame 0 frame) right
  have hcap : 3 + spare + old + 1 = cap + 3 := by simp only [cap]; omega
  rw [hcap] at hw
  obtain ⟨e, he, hx⟩ := seq_bounded_runs FramedOuterReset.machine fillCell _ _ _ d c .accept hw hv
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward resetCell _ _ _ 2 e .accept
    (RemoteAdd.inward_run 0 old base word (3 + spare + 1) frame right) hx
  exact ⟨k, by simp only [cellRuntime]; omega, hr⟩

def cellPolynomial : Polynomial := Polynomial.add FramedOuterReset.polynomial [55, 12]

theorem cellRuntime_le (width old base written n : Nat) (h : width + old + base + written ≤ n) :
    cellRuntime width old base written ≤ cellPolynomial.eval n := by
  have hr := FramedOuterReset.runtime_le old base written n (by omega)
  simp only [cellRuntime, cellPolynomial, Polynomial.eval_add, Polynomial.eval]
  omega

end PNP.Intuitionistic.SATArithmetic.RowFieldPrepare
