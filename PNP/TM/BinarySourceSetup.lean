import PNP.TM.BinarySpan
import PNP.TM.FramedOutputEquiv

/-! Close a generated binary word with the two marks required for a source
segment followed by a zero unary register and empty output. The five-state
machine preserves the binary source and both exterior frames. -/
namespace PNP.TM.BinarySourceSetup

open PNP.Strings SegmentScan FramedOutput

def inputTape (values : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  FramedSourceLoop.marked (values.map bitToSymbol ++ List.replicate capacity .blank ++ right) left

def outputTape (values : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  BinarySpan.tape values (.mark :: (List.replicate capacity .blank ++ right)) left

def machine : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .blank => ⟨.running 2, .mark, .right⟩
    | 2, .blank => ⟨.running 3, .mark, .left⟩
    | 3, .mark => ⟨.running 4, .mark, .left⟩
    | 4, .zero | 4, .one => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem run (values : BitString) (spare : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start, inputTape values (spare + 2) left right⟩ (2 * values.length + 5) =
      ⟨.halted .accept, outputTape values spare left right⟩ := by
  let tail := List.replicate spare Symbol.blank ++ right
  have h0 := step_right machine 0 .mark .mark (.running 1) left
    (values.map bitToSymbol ++ .blank :: .blank :: tail) rfl
  have h1 := scan_bits_right machine 1 values (.mark :: left) (.blank :: .blank :: tail) (by intro b; cases b <;> rfl)
  have h2 := step_right machine 1 .blank .mark (.running 2)
    ((values.map bitToSymbol).reverse ++ .mark :: left) (.blank :: tail) rfl
  have h3 := step_left machine 2 .blank .mark (.running 3)
    (.mark :: ((values.map bitToSymbol).reverse ++ .mark :: left)) tail rfl
  have h4 := step_fromLeft machine 3 .mark .mark (.running 4)
    ((values.map bitToSymbol).reverse ++ .mark :: left) (.mark :: tail) rfl
  have h5 := scan_bits_left machine 4 values (.mark :: left) (.mark :: .mark :: tail) (by intro b; cases b <;> rfl)
  have h6 : steps machine ⟨.running 4, fromLeft (.mark :: left) (values.map bitToSymbol ++ .mark :: .mark :: tail)⟩ 1 =
      ⟨.halted .accept, outputTape values spare left right⟩ := rfl
  have ht := chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) (k := 1) h3) (k := 1) h4) h5) h6
  have he : 1 + values.length + 1 + 1 + 1 + values.length + 1 = 2 * values.length + 5 := by omega
  rw [he] at ht
  simpa only [inputTape, FramedSourceLoop.marked, tail, List.replicate_succ, List.cons_append, List.append_assoc] using ht

def enter : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept, .mark, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def fromZero : TM 6 := seq enter machine

theorem fromZero_run (values : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * values.length + 6 ∧
      steps fromZero ⟨.running fromZero.start, layout 0 values (spare + 2) left right⟩ k =
        ⟨.halted .accept, outputTape values spare (.mark :: left) right⟩ := by
  have he : steps enter ⟨.running enter.start, layout 0 values (spare + 2) left right⟩ 1 =
      ⟨.halted .accept, inputTape values (spare + 2) (.mark :: left) right⟩ := rfl
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs enter machine _ _ _ 1 (2 * values.length + 5) .accept
    he (run values spare (.mark :: left) right)
  exact ⟨k, by omega, ht⟩

end PNP.TM.BinarySourceSetup
