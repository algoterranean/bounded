import PNP.TM.FramedAffine
import PNP.TM.RemoteMultiply
import PNP.TM.FramedSeed
import PNP.Intuitionistic.BoundedSAT

/-! Actual unary arithmetic for the frozen tableau dimensions. The window
machine computes inputLength+2*clock+4. The main 137-state machine starts with
clock, window width and state count, retains clock and width, computes the row
width and seeds a new register holding (clock+1)*rowWidth. Parsing these input
fields from a raw instance remains a separate frontend obligation. -/

namespace PNP.Intuitionistic.SATArithmetic.TableauDimensions

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def windowMachine : TM 67 := FramedAffine.machine 2 4
def rowMachine : TM 77 := FramedAffine.machine 5 2

theorem window_run (input : BitString) (clock : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ FramedAffine.runtime 2 4 clock input.length word.length ∧
      steps windowMachine ⟨.running windowMachine.start,
        FramedFor.inputTape clock input.length word (2 * clock + spare + 5) left right⟩ k =
        ⟨.halted .accept, layout (WindowHistory.width input clock) word (spare + 1) (innerFrame clock left) right⟩ := by
  have hr := FramedAffine.run 2 4 clock input.length word spare left right
  have hc : clock * 2 + 4 + spare + 1 = 2 * clock + spare + 5 := by omega
  rw [hc] at hr
  simpa only [windowMachine, WindowHistory.width, Nat.mul_comm] using hr

theorem row_run (n width : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ FramedAffine.runtime 5 2 width n word.length ∧
      steps rowMachine ⟨.running rowMachine.start,
        FramedFor.inputTape width n word (5 * width + spare + 3) left right⟩ k =
        ⟨.halted .accept, layout (TableauHistory.rowWidth n width) word (spare + 1) (innerFrame width left) right⟩ := by
  have hr := FramedAffine.run 5 2 width n word spare left right
  have hc : width * 5 + 2 + spare + 1 = 5 * width + spare + 3 := by omega
  rw [hc] at hr
  simpa only [rowMachine, TableauHistory.rowWidth, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def finish : TM 17 := seq inward FramedAdd.machine
def multiply : TM 43 := seq RemoteMultiply.machine finish
def returnTail : TM 45 := seq outward multiply
def returnToClock : TM 47 := seq outward returnTail
def seed : TM 58 := seq FramedSeed.machine returnToClock
def row : TM 135 := seq rowMachine seed
def machine : TM 137 := seq inward row

def space (n width clock : Nat) : Nat := 5 * width + TableauHistory.variables n width clock + 3

def runtime (n width clock written : Nat) : Nat :=
  FramedAffine.runtime 5 2 width n written +
  RemoteMultiply.runtime clock width (TableauHistory.rowWidth n width) 0 written +
  FramedAdd.runtime (TableauHistory.rowWidth n width) (clock * TableauHistory.rowWidth n width) written +
  2 * clock + 2 * width + 2 * TableauHistory.rowWidth n width + 2 * written + 16

theorem run (n width clock : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime n width clock word.length ∧
      steps machine ⟨.running machine.start,
        RemoteAdd.inputTape clock width n word (space n width clock + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (TableauHistory.variables n width clock) word (spare + 1)
          (innerFrame (TableauHistory.rowWidth n width) (innerFrame width (innerFrame clock left))) right⟩ := by
  let r := TableauHistory.rowWidth n width
  let v := TableauHistory.variables n width clock
  let frame := innerFrame clock left
  let rowFrame := innerFrame width frame
  have hv : v = clock * r + r := by simp [v, r, TableauHistory.variables, Nat.add_mul]
  obtain ⟨a, ha, ht⟩ := FramedAdd.run r (clock * r) word spare rowFrame right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs inward FramedAdd.machine _ _ _ (width + 2) a .accept
    (RemoteAdd.inward_run width r (clock * r) word (r + spare + 1) frame right) ht
  obtain ⟨c, hc, hm⟩ := RemoteMultiply.run clock width r 0 word (r + spare) left right
  simp only [Nat.zero_add] at hm
  obtain ⟨d, hd, hdRun⟩ := seq_bounded_runs RemoteMultiply.machine finish _ _ _ c b .accept hm hu
  have hbackClock := FramedSourceLoop.outward_run clock
    (RemoteAdd.suffix width [] 0 (RemoteAdd.suffix r [] 0 (RemoteAdd.suffix 0 word (v + spare + 1) right))) left
  have hbackWidth := RemoteAdd.outward_run width r 0 word (v + spare + 1) frame right
  have hseedCap : clock * r + (r + spare) + 1 = v + spare + 1 := by omega
  rw [hseedCap] at hdRun
  obtain ⟨e, he, heRun⟩ := seq_bounded_runs outward multiply _ _ _ (clock + 2) d .accept hbackClock hdRun
  obtain ⟨f, hf, hfRun⟩ := seq_bounded_runs outward returnTail _ _ _ (width + 2) e .accept hbackWidth heRun
  obtain ⟨g, hg, hgRun⟩ := FramedSeed.run r word (v + spare) rowFrame right
  obtain ⟨j, hj, hjRun⟩ := seq_bounded_runs FramedSeed.machine returnToClock _ _ _ g f .accept hgRun hfRun
  obtain ⟨l, hl, hlRun⟩ := row_run n width word (v + spare + 1) frame right
  obtain ⟨m, hmBound, hmRun⟩ := seq_bounded_runs rowMachine seed _ _ _ l j .accept hlRun hjRun
  have hcap : 5 * width + (v + spare + 1) + 3 = space n width clock + spare + 1 := by simp only [space, v]; omega
  rw [hcap] at hmRun
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward row _ _ _ (clock + 2) m .accept
    (RemoteAdd.inward_run clock width n word (space n width clock + spare + 1) left right) hmRun
  refine ⟨k, ?_, ?_⟩
  · simp only [runtime, r] at *
    omega
  · simpa only [← hv] using hr

def dimensionPolynomial : Polynomial := [2, 6]
def productPolynomial : Polynomial := [2, 8, 5]
def polynomial : Polynomial := Polynomial.add
  (Polynomial.add (FramedAffine.polynomial 5 2) (Polynomial.compose RemoteMultiply.polynomial dimensionPolynomial))
  (Polynomial.add (Polynomial.compose FramedAdd.polynomial productPolynomial) [20, 12])

theorem runtime_le (n width clock written limit : Nat) (h : clock + width + n + written ≤ limit) :
    runtime n width clock written ≤ polynomial.eval limit := by
  have ha := FramedAffine.runtime_le 5 2 width n written limit (by omega)
  have hr : TableauHistory.rowWidth n width ≤ 5 * limit + 2 := by simp only [TableauHistory.rowWidth]; omega
  have hm := Nat.mul_le_mul (show clock ≤ limit by omega) hr
  have hd : dimensionPolynomial.eval limit = 6 * limit + 2 := by simp [dimensionPolynomial, Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  have hp : productPolynomial.eval limit = 5 * limit * limit + 8 * limit + 2 := by
    simp [productPolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  have ht := RemoteMultiply.runtime_le clock width (TableauHistory.rowWidth n width) 0 written
    (dimensionPolynomial.eval limit) (by rw [hd]; simp only [TableauHistory.rowWidth]; omega)
  have he : limit * (5 * limit + 2) = 5 * limit * limit + 2 * limit := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hm
  have hf := FramedAdd.runtime_le (TableauHistory.rowWidth n width) (clock * TableauHistory.rowWidth n width) written
    (productPolynomial.eval limit) (by rw [hp]; omega)
  have hl : 2 * clock + 2 * width + 2 * TableauHistory.rowWidth n width + 2 * written + 16 ≤
      Polynomial.eval [20, 12] limit := by
    simp only [TableauHistory.rowWidth, Polynomial.eval]
    omega
  rw [polynomial, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval_compose]
  simp only [runtime]
  omega

theorem run_blank_tail (n width clock : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime n width clock word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape clock width n word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (TableauHistory.variables n width clock) word 0
          (innerFrame (TableauHistory.rowWidth n width) (innerFrame width (innerFrame clock left))) []) := by
  obtain ⟨k, hk, hr⟩ := run n width clock word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space n width clock + 0 + 1) left).symm hr
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

theorem bounded_variables_run (n : Nat) (input word : BitString) (clock : Nat) (left : List Symbol) :
    ∃ k, k ≤ runtime n (WindowHistory.width input clock) clock word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape clock (WindowHistory.width input clock) n word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (BoundedSAT.variableBound n input clock) word 0
          (innerFrame (TableauHistory.rowWidth n (WindowHistory.width input clock))
            (innerFrame (WindowHistory.width input clock) (innerFrame clock left))) []) :=
  run_blank_tail n (WindowHistory.width input clock) clock word left

end PNP.Intuitionistic.SATArithmetic.TableauDimensions
