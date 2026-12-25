import PNP.Intuitionistic.RowSourceWriter

/-! Reload the state-field count across both the retained window width and
the zero working field. This supplies the missing register operation for
reusing the complete row writer in a tape-controlled outer loop. -/

namespace PNP.Intuitionistic.SATArithmetic.RowStateLoad

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def data (width count base : Nat) (word : BitString) (capacity : Nat) (right : List Symbol) : List Symbol :=
  RemoteAdd.suffix width [] 0 (RemoteAdd.suffix 0 [] 0
    (RemoteAdd.suffix count [] 0 (RemoteAdd.suffix base word capacity right)))
def inputTape (source width count base : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  FramedSourceLoop.inputTape source (data width count base word capacity right) left

def addTail : TM 31 := seq RemoteOuterAdd.body outward
def addBody : TM 33 := seq inward addTail
def addMachine : TM 38 := FramedFor.controller addBody

theorem addBody_run (width count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * width + 2 * count + 4 * base + 4 * word.length + 22 ∧
      steps addBody ⟨.running addBody.start, RemoteMultiply.inputTape width 0 count base word (spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteMultiply.inputTape width 0 (count + 1) base word spare left right⟩ := by
  obtain ⟨a, ha, ht⟩ := RemoteOuterAdd.body_run 0 count base word spare (innerFrame width left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs RemoteOuterAdd.body outward _ _ _ a (width + 2) .accept ht
    (FramedSourceLoop.outward_run width (RemoteAdd.suffix 0 [] 0
      (RemoteAdd.suffix (count + 1) [] 0 (RemoteAdd.suffix base word spare right))) left)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward addTail _ _ _ (width + 2) b .accept
    (FramedSourceLoop.inward_run width (RemoteAdd.suffix 0 [] 0
      (RemoteAdd.suffix count [] 0 (RemoteAdd.suffix base word (spare + 1) right))) left) hu
  exact ⟨k, by omega, hr⟩

def addRuntime (source width count base written : Nat) : Nat :=
  source * (2 * width + 2 * count + 4 * source + 4 * base + 4 * written + 26) + 2

theorem add_run (source width count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ addRuntime source width count base word.length ∧
      steps addMachine ⟨.running addMachine.start,
        inputTape source width count base word (source + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteMultiply.inputTape width 0 (count + source) base word (spare + 1)
          (innerFrame source left) right⟩ := by
  let stage := fun i => data width (count + i) base word (source - i + spare + 1) right
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run addBody stage source
    (2 * width + 2 * (count + source) + 4 * base + 4 * word.length + 22) left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := addBody_run width (count + i) base word (source - (i + 1) + spare + 1) frame right
      have hc : source - (i + 1) + spare + 1 + 1 = source - i + spare + 1 := by omega
      rw [hc] at ht
      refine ⟨j, by omega, ?_⟩
      simpa only [stage, data, FramedSourceLoop.marked, RemoteMultiply.inputTape, RemoteAdd.suffix,
        FramedFor.inputTape, Nat.add_assoc, List.map_nil, List.replicate_zero, List.nil_append] using ht)
  refine ⟨k, ?_, ?_⟩
  · have he : 2 * width + 2 * (count + source) + 4 * base + 4 * word.length + 22 + 2 * source + 4 =
        2 * width + 2 * count + 4 * source + 4 * base + 4 * word.length + 26 := by omega
    simpa only [addRuntime, he] using hk
  · simpa only [addMachine, stage, data, inputTape, RemoteMultiply.inputTape,
      FramedSourceLoop.inputTape, FramedSourceLoop.marked, RemoteAdd.suffix, FramedFor.inputTape,
      Nat.sub_zero, Nat.sub_self, Nat.zero_add, Nat.add_zero,
      List.map_nil, List.replicate_zero, List.nil_append] using hr

def addPolynomial : Polynomial := [2, 26, 4]

theorem addRuntime_le (source width count base written n : Nat) (h : source + width + count + base + written ≤ n) :
    addRuntime source width count base written ≤ addPolynomial.eval n := by
  have hm := Nat.mul_le_mul (show source ≤ n by omega)
    (show 2 * width + 2 * count + 4 * source + 4 * base + 4 * written + 26 ≤ 4 * n + 26 by omega)
  have he : addPolynomial.eval n = n * (4 * n + 26) + 2 := by
    simp [addPolynomial, Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  rw [addRuntime, he]
  omega

def backSource : TM 40 := seq outward addMachine
def backWidth : TM 42 := seq outward backSource
def backZero : TM 44 := seq outward backWidth
def reset : TM 78 := seq FramedOuterReset.machine backZero
def enterZero : TM 80 := seq inward reset
def enterWidth : TM 82 := seq inward enterZero
def machine : TM 84 := seq inward enterWidth

def runtime (source width old base written : Nat) : Nat :=
  FramedOuterReset.runtime old base written + addRuntime source width 0 base written + 2 * source + 2 * width + 12

theorem run (source width old base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime source width old base word.length ∧
      steps machine ⟨.running machine.start,
        inputTape source width old base word (source + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteMultiply.inputTape width 0 source base word (spare + old + 1)
          (innerFrame source left) right⟩ := by
  let sourceFrame := innerFrame source left
  let widthFrame := innerFrame width sourceFrame
  let cap := source + (spare + old) + 1
  obtain ⟨a, ha, ht⟩ := add_run source width 0 base word (spare + old) left right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs outward addMachine _ _ _ (source + 2) a .accept
    (FramedSourceLoop.outward_run source (data width 0 base word cap right) left) ht
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs outward backSource _ _ _ (width + 2) b .accept
    (FramedSourceLoop.outward_run width (RemoteAdd.suffix 0 [] 0
      (RemoteAdd.suffix 0 [] 0 (RemoteAdd.suffix base word cap right))) sourceFrame) hu
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs outward backWidth _ _ _ 2 c .accept
    (RemoteAdd.outward_run 0 0 base word cap widthFrame right) hv
  obtain ⟨e, he, hx⟩ := FramedOuterReset.run old base word (source + spare) (innerFrame 0 widthFrame) right
  have hcap : source + spare + old + 1 = cap := by simp only [cap]; omega
  rw [hcap] at hx
  obtain ⟨f, hf, hy⟩ := seq_bounded_runs FramedOuterReset.machine backZero _ _ _ e d .accept hx hw
  obtain ⟨g, hg, hz⟩ := seq_bounded_runs inward reset _ _ _ 2 f .accept
    (RemoteAdd.inward_run 0 old base word (source + spare + 1) widthFrame right) hy
  obtain ⟨i, hi, hiRun⟩ := seq_bounded_runs inward enterZero _ _ _ (width + 2) g .accept
    (FramedSourceLoop.inward_run width (RemoteAdd.suffix 0 [] 0
      (RemoteAdd.suffix old [] 0 (RemoteAdd.suffix base word (source + spare + 1) right))) sourceFrame) hz
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward enterWidth _ _ _ (source + 2) i .accept
    (FramedSourceLoop.inward_run source (data width old base word (source + spare + 1) right) left) hiRun
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.zero_add] using hr

def polynomial : Polynomial := Polynomial.add FramedOuterReset.polynomial (Polynomial.add addPolynomial [12, 2])

theorem runtime_le (source width old base written n : Nat) (h : source + width + old + base + written ≤ n) :
    runtime source width old base written ≤ polynomial.eval n := by
  have hr := FramedOuterReset.runtime_le old base written n (by omega)
  have ha := addRuntime_le source width 0 base written n (by omega)
  simp only [runtime, polynomial, Polynomial.eval_add, Polynomial.eval]
  omega

theorem input_blank_tail (source width count base : Nat) (word : BitString) (capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape source width count base word capacity left []) (inputTape source width count base word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (List.replicate source .one ++ .mark :: (List.replicate width .one ++ .mark ::
    .mark :: (List.replicate count .one ++ .mark :: (List.replicate base .one ++ .mark :: word.map bitToSymbol)))) capacity
  simpa [inputTape, data, RemoteAdd.suffix, FramedSourceLoop.inputTape, SegmentScan.fromRight, List.append_assoc] using ht

theorem run_blank_tail (source width old base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime source width old base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape source width old base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteMultiply.inputTape width 0 source base word 0 (innerFrame source left) []) := by
  obtain ⟨k, hk, ht⟩ := run source width old base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail _ _ _ _ _ (source + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteMultiply.input_blank_tail _ _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.RowStateLoad
