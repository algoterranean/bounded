import PNP.TM.ExhaustiveSearch
import PNP.TM.UnaryLength

/-! Prepare exhaustive search from raw binary input. An actual finite machine
preserves the input between marks, counts its length in an exterior unary
field, then turns that field into a zero binary counter of length |input|+1.
The proof reuses the checked unary-register routines and counts every call. -/
namespace PNP.TM.SearchSetup

open SegmentScan BinaryCounter

def delimit : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .blank => ⟨.running 2, .mark, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 2, .blank => ⟨.running 3, .mark, .left⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem delimit_run (word : List Bool) :
    steps delimit (initConfig delimit word) (2 * word.length + 4) =
      ⟨.halted .accept, fromRight [.mark] (word.map bitToSymbol ++ [.mark])⟩ := by
  -- The two initial steps expose a trailing blank on the empty input only.
  have h0 : steps delimit (initConfig delimit word) 2 =
      ⟨.running 2, fromRight [.mark] (word.map bitToSymbol)⟩ := by cases word <;> rfl
  have h1 := scan_right delimit 2 id (word.map bitToSymbol) [.mark] [] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.append_nil, List.map_id, List.length_map] at h1
  have h2 : steps delimit
      ⟨.running 2, fromRight ((word.map bitToSymbol).reverse ++ [.mark]) []⟩ 1 =
      ⟨.running 3, fromLeft ((word.map bitToSymbol).reverse ++ [.mark]) [.mark]⟩ := by
    cases word <;> simp [steps, step, fromRight, fromLeft, delimit, Tape.read, Tape.write,
      applyMove, Tape.moveLeft]
    all_goals cases (List.map bitToSymbol _).reverse <;> rfl
  have h3 := scan_left delimit 3 id (word.map bitToSymbol).reverse [.mark] [.mark] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h3
  have h4 := step_right delimit 3 .mark .mark (.halted .accept) []
    (word.map bitToSymbol ++ [.mark]) rfl
  have h := chain (chain (chain (chain h0 h1) h2) h3) (j := 1) h4
  rwa [show 2 + word.length + 1 + word.length + 1 = 2 * word.length + 4 by omega] at h

def clear : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 2, .zero, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem bits_zero (n : Nat) : bits 0 n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits, ih, List.replicate_succ]

theorem clear_run (count : Nat) (right : List Symbol) (hr : right ≠ []) :
    steps clear ⟨.running clear.start, RemoteRegister.cursor [] count right⟩ (count + 3) =
      ⟨.halted .accept, layout (bits 0 count) [] right⟩ := by
  have h0 : steps clear ⟨.running clear.start, RemoteRegister.cursor [] count right⟩ 2 =
      ⟨.running 2, fromLeft (List.replicate count .one ++ [.mark]) (.mark :: right)⟩ := by
    cases right with
    | nil => contradiction
    | cons s rest => cases count <;> rfl
  have h1 := scan_left clear 2 (fun _ => .zero) (List.replicate count .one) [.mark] (.mark :: right) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_replicate, List.reverse_replicate] at h1
  have h2 : steps clear
      ⟨.running 2, fromLeft [.mark] (List.replicate count .zero ++ .mark :: right)⟩ 1 =
      ⟨.halted .accept, layout (bits 0 count) [] right⟩ := by
    simp only [bits_zero, layout, List.map_replicate, bitToSymbol]
    rfl
  have h := chain (chain h0 h1) h2
  rwa [show 2 + count + 1 = count + 3 by omega] at h

def seedMachine : TM 10 := seq delimit (UnaryLength.seed true)
def countMachine : TM 25 := seq seedMachine UnaryLength.machine
def machine : TM 28 := seq countMachine clear

def outputTape (word : List Bool) : Tape :=
  layout (bits 0 (word.length + 1)) [] (word.map bitToSymbol ++ [.mark])

def time (length : Nat) : Nat := 2 * length * length + 13 * length + 17

theorem run (word : List Bool) :
    ∃ t, t ≤ time word.length ∧
      steps machine (initConfig machine word) t = ⟨.halted .accept, outputTape word⟩ := by
  have hseed := UnaryLength.seed_run true (word.map bitToSymbol ++ [.mark])
  obtain ⟨i, hi, hp⟩ := seq_bounded_runs delimit (UnaryLength.seed true) _ _ _
    (2 * word.length + 4) 6 .accept (delimit_run word) hseed
  obtain ⟨j, hj, hc⟩ := UnaryLength.run word [] 1 []
  simp only [List.nil_append, List.length_nil] at hc hj
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs seedMachine UnaryLength.machine _ _ _ i j .accept hp hc
  have hf := clear_run (1 + word.length) (word.map bitToSymbol ++ [.mark]) (by simp)
  obtain ⟨l, hl, he⟩ := seq_bounded_runs countMachine clear _ _ _ k (1 + word.length + 3) .accept ht hf
  refine ⟨l, ?_, ?_⟩
  · simp only [time, UnaryLength.time, Nat.mul_add, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_left_comm] at *
    omega
  · simpa only [outputTape, Nat.add_comm 1] using he

def searchMachine (checker : TM n) : TM (28 + (n + 4)) :=
  seq machine (ExhaustiveSearch.machine checker)

/-- Raw input to a complete finite search, conditional only on the supplied
checker's behavior on each assignment and its restored physical tape. -/
theorem search_run (checker : TM n) (word : List Bool) (test : Nat → Bool) (budget : Nat)
    (hs : ExhaustiveSearch.CheckerSpec checker test (word.length + 1) budget []
      (word.map bitToSymbol ++ [.mark])) :
    ∃ t output, t ≤ time word.length +
        2 ^ (word.length + 1) * (budget + 2 * (word.length + 1) + 3) ∧
      steps (searchMachine checker) (initConfig (searchMachine checker) word) t =
        ⟨.halted (if ExhaustiveSearch.anyFrom test 0 (2 ^ (word.length + 1))
          then .accept else .reject), output⟩ := by
  obtain ⟨i, hi, hp⟩ := run word
  obtain ⟨j, output, hj, he⟩ := ExhaustiveSearch.search_all checker hs
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs machine (ExhaustiveSearch.machine checker)
    _ _ _ i j _ hp he
  exact ⟨k, output, by omega, hr⟩

end PNP.TM.SearchSetup
