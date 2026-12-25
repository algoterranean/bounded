import PNP.TM.SegmentScan
import PNP.TM.TapeEquivStep
import PNP.Strings

/-! Consume the exterior unary state as a remote row counter. A consumed
cell becomes zero. Exhaustion restores all spent cells to ones. Both exits
restore the binary source cursor and prefix, preserving arbitrary suffixes. -/

namespace PNP.TM.RemoteCounter

open PNP.Strings SegmentScan

def scan (b : Bool) : Fin 13 := if b then 2 else 1
def test (b : Bool) : Fin 13 := if b then 4 else 3
def home (b : Bool) : Fin 13 := if b then 6 else 5
def seek (b : Bool) : Fin 13 := if b then 8 else 7
def restore (b : Bool) : Fin 13 := if b then 10 else 9
def finish (b : Bool) : Fin 13 := if b then 12 else 11

def machine : TM 13 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .left⟩
    | 0, .one => ⟨.running 2, .blank, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 1, .mark => ⟨.running 3, .mark, .left⟩
    | 2, .mark => ⟨.running 4, .mark, .left⟩
    | 3, .zero => ⟨.running 3, .zero, .left⟩
    | 4, .zero => ⟨.running 4, .zero, .left⟩
    | 3, .one => ⟨.running 5, .zero, .right⟩
    | 4, .one => ⟨.running 6, .zero, .right⟩
    | 3, .mark => ⟨.running 9, .mark, .right⟩
    | 4, .mark => ⟨.running 10, .mark, .right⟩
    | 5, .zero => ⟨.running 5, .zero, .right⟩
    | 6, .zero => ⟨.running 6, .zero, .right⟩
    | 5, .mark => ⟨.running 7, .mark, .right⟩
    | 6, .mark => ⟨.running 8, .mark, .right⟩
    | 7, .zero | 7, .one => ⟨.running 7, s, .right⟩
    | 8, .zero | 8, .one => ⟨.running 8, s, .right⟩
    | 7, .blank => ⟨.halted .accept, .zero, .stay⟩
    | 8, .blank => ⟨.halted .accept, .one, .stay⟩
    | 9, .zero => ⟨.running 9, .one, .right⟩
    | 10, .zero => ⟨.running 10, .one, .right⟩
    | 9, .mark => ⟨.running 11, .mark, .right⟩
    | 10, .mark => ⟨.running 12, .mark, .right⟩
    | 11, .zero | 11, .one => ⟨.running 11, s, .right⟩
    | 12, .zero | 12, .one => ⟨.running 12, s, .right⟩
    | 11, .blank => ⟨.halted .reject, .zero, .stay⟩
    | 12, .blank => ⟨.halted .reject, .one, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def frame (used remaining : Nat) (older : List Symbol) : List Symbol :=
  List.replicate used .zero ++ (List.replicate remaining .one ++ .mark :: older)

def layout (before : BitString) (used remaining : Nat) (older rest : List Symbol) : Tape :=
  fromRight ((before.map bitToSymbol).reverse ++ .mark :: frame used remaining older) rest

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem enter (b : Bool) (before : BitString) (used remaining : Nat) (older rest : List Symbol) :
    steps machine ⟨.running 0, layout before used remaining older (bitToSymbol b :: rest)⟩
      (before.length + used + 2) = ⟨.running (test b),
        fromLeft (List.replicate remaining .one ++ .mark :: older)
          (List.replicate used .zero ++ .mark :: (before.map bitToSymbol ++ .blank :: rest))⟩ := by
  have h0 := step_left machine 0 (bitToSymbol b) .blank (.running (scan b))
    ((before.map bitToSymbol).reverse ++ .mark :: frame used remaining older) rest (by cases b <;> rfl)
  have h1 := scan_left machine (scan b) id (before.map bitToSymbol).reverse
    (.mark :: frame used remaining older) (.blank :: rest) (by
      intro s hs; obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> cases v <;> rfl)
  simp only [List.map_id, List.reverse_reverse] at h1
  have h2 := step_fromLeft machine (scan b) .mark .mark (.running (test b))
    (frame used remaining older) (before.map bitToSymbol ++ .blank :: rest) (by cases b <;> rfl)
  have h3 := scan_left machine (test b) id (List.replicate used .zero)
    (List.replicate remaining .one ++ .mark :: older) (.mark :: (before.map bitToSymbol ++ .blank :: rest)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate] at h3
  simpa [layout, frame, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3

theorem consume (b : Bool) (before : BitString) (used remaining : Nat) (older rest : List Symbol) :
    steps machine ⟨.running 0, layout before used (remaining + 1) older (bitToSymbol b :: rest)⟩
      (2 * before.length + 2 * used + 5) =
      ⟨.halted .accept, layout before (used + 1) remaining older (bitToSymbol b :: rest)⟩ := by
  let T := .mark :: (before.map bitToSymbol ++ .blank :: rest)
  let O := List.replicate remaining Symbol.one ++ .mark :: older
  have h0 := enter b before used (remaining + 1) older rest
  have h1 := step_right machine (test b) .one .zero (.running (home b)) O
    (List.replicate used .zero ++ T) (by cases b <;> rfl)
  have h2 := scan_right machine (home b) id (List.replicate used .zero) (.zero :: O) T (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate] at h2
  have h3 := step_right machine (home b) .mark .mark (.running (seek b))
    (List.replicate used .zero ++ .zero :: O) (before.map bitToSymbol ++ .blank :: rest) (by cases b <;> rfl)
  have h4 := scan_right machine (seek b) id (before.map bitToSymbol)
    (.mark :: (List.replicate used .zero ++ .zero :: O)) (.blank :: rest) (by
      intro s hs; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs; cases b <;> cases v <;> rfl)
  simp only [List.map_id] at h4
  have h5 : steps machine ⟨.running (seek b), fromRight
      ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate used .zero ++ .zero :: O)) (.blank :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight
      ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate used .zero ++ .zero :: O)) (bitToSymbol b :: rest)⟩ := by
    cases b <;> rfl
  have ht := chain (k := 1) (by simpa only [List.replicate_succ, O, T] using h0) h1
  have htotal := chain (chain (chain (chain ht h2) (k := 1) h3) h4) h5
  have hc : List.replicate used Symbol.zero ++ .zero :: O = List.replicate (used + 1) .zero ++ O := by
    rw [List.replicate_succ']; simp
  simp only [hc] at htotal
  simpa [layout, frame, O, List.append_assoc, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal

/-- Reject is the restored "counter exhausted" decision, not a malformed
    input claim. A row selector maps it to successful selection. -/
theorem empty (b : Bool) (before : BitString) (used : Nat) (older rest : List Symbol) :
    steps machine ⟨.running 0, layout before used 0 older (bitToSymbol b :: rest)⟩
      (2 * before.length + 2 * used + 5) =
      ⟨.halted .reject, layout before 0 used older (bitToSymbol b :: rest)⟩ := by
  let T := .mark :: (before.map bitToSymbol ++ .blank :: rest)
  have h0 := enter b before used 0 older rest
  have h1 := step_right machine (test b) .mark .mark (.running (restore b)) older
    (List.replicate used .zero ++ T) (by cases b <;> rfl)
  have h2 := scan_right machine (restore b) (fun _ => .one) (List.replicate used .zero) (.mark :: older) T (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_replicate, List.reverse_replicate] at h2
  have h3 := step_right machine (restore b) .mark .mark (.running (finish b))
    (List.replicate used .one ++ .mark :: older) (before.map bitToSymbol ++ .blank :: rest) (by cases b <;> rfl)
  have h4 := scan_right machine (finish b) id (before.map bitToSymbol)
    (.mark :: (List.replicate used .one ++ .mark :: older)) (.blank :: rest) (by
      intro s hs; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs; cases b <;> cases v <;> rfl)
  simp only [List.map_id] at h4
  have h5 : steps machine ⟨.running (finish b), fromRight
      ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate used .one ++ .mark :: older)) (.blank :: rest)⟩ 1 =
      ⟨.halted .reject, fromRight
      ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate used .one ++ .mark :: older)) (bitToSymbol b :: rest)⟩ := by
    cases b <;> rfl
  have ht := chain (k := 1) (by simpa only [List.replicate_zero, List.nil_append, T] using h0) h1
  simpa [layout, frame, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    chain (chain (chain (chain ht h2) (k := 1) h3) h4) h5

end PNP.TM.RemoteCounter
