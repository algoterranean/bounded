import PNP.TM.StateRegister

/-! Clear the exterior state register from a cursor inside a binary master.
The cursor's binary symbol is temporarily replaced by a blank. Both the
prefix and cursor are restored after clearing, without moving the master. -/

namespace PNP.TM.RemoteStateClear

open PNP.Strings SegmentScan Tape

def seek (b : Bool) : Fin 9 := if b then 1 else 2
def erase (b : Bool) : Fin 9 := if b then 3 else 4
def home (b : Bool) : Fin 9 := if b then 5 else 6
def restore (b : Bool) : Fin 9 := if b then 7 else 8

def machine : TM 9 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .blank, .left⟩
    | 0, .zero => ⟨.running 2, .blank, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 1, .mark => ⟨.running 3, .mark, .left⟩
    | 2, .mark => ⟨.running 4, .mark, .left⟩
    | 3, .one => ⟨.running 3, .blank, .left⟩
    | 4, .one => ⟨.running 4, .blank, .left⟩
    | 3, .mark => ⟨.running 5, .blank, .right⟩
    | 4, .mark => ⟨.running 6, .blank, .right⟩
    | 5, .blank => ⟨.running 5, .blank, .right⟩
    | 6, .blank => ⟨.running 6, .blank, .right⟩
    | 5, .mark => ⟨.running 7, .mark, .right⟩
    | 6, .mark => ⟨.running 8, .mark, .right⟩
    | 7, .zero | 7, .one => ⟨.running 7, s, .right⟩
    | 8, .zero | 8, .one => ⟨.running 8, s, .right⟩
    | 7, .blank => ⟨.halted .accept, .one, .stay⟩
    | 8, .blank => ⟨.halted .accept, .zero, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def inputTape (before : BitString) (old : Nat) (source : List Symbol) : Tape :=
  fromRight ((before.map bitToSymbol).reverse ++ .mark :: RetainedStart.stateFrame old) source

def outputTape (before : BitString) (old : Nat) (source : List Symbol) : Tape :=
  fromRight ((before.map bitToSymbol).reverse ++ .mark :: List.replicate (old + 1) .blank) source

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem clear_exact (before : BitString) (old : Nat) (b : Bool) (later : List Symbol) :
    steps machine ⟨.running machine.start, inputTape before old (bitToSymbol b :: later)⟩
      (2 * before.length + 2 * old + 5) =
      ⟨.halted .accept, outputTape before old (bitToSymbol b :: later)⟩ := by
  let tail := before.map bitToSymbol ++ .blank :: later
  have h0 := step_left machine 0 (bitToSymbol b) .blank (.running (seek b))
    ((before.map bitToSymbol).reverse ++ .mark :: RetainedStart.stateFrame old) later (by cases b <;> rfl)
  have h1 := scan_left machine (seek b) id (before.map bitToSymbol).reverse
    (.mark :: RetainedStart.stateFrame old) (.blank :: later) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> cases a <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h1
  have h2 := step_fromLeft machine (seek b) .mark .mark (.running (erase b))
    (RetainedStart.stateFrame old) tail (by cases b <;> rfl)
  have h3 := scan_left machine (erase b) (fun _ => .blank) (List.replicate old .one) [.mark] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_replicate, List.reverse_replicate, List.length_replicate] at h3
  have h4 := step_right machine (erase b) .mark .blank (.running (home b)) []
    (List.replicate old .blank ++ .mark :: tail) (by cases b <;> rfl)
  have h5 := scan_right machine (home b) id (List.replicate old .blank) [.blank] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h5
  have h6 := step_right machine (home b) .mark .mark (.running (restore b))
    (List.replicate old .blank ++ [.blank]) tail (by cases b <;> rfl)
  have h7 := scan_right machine (restore b) id (before.map bitToSymbol)
    (.mark :: (List.replicate old .blank ++ [.blank])) (.blank :: later) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; cases b <;> cases a <;> rfl)
  simp only [List.map_id, List.length_map] at h7
  have h8 : steps machine ⟨.running (restore b), fromRight
      ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate old .blank ++ [.blank])) (.blank :: later)⟩ 1 =
      ⟨.halted .accept, fromRight
        ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate old .blank ++ [.blank])) (bitToSymbol b :: later)⟩ := by
    cases b <;> rfl
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3)
    (k := 1) h4) h5) (k := 1) h6) h7) h8
  have htime : 1 + before.length + 1 + old + 1 + old + 1 + before.length + 1 =
      2 * before.length + 2 * old + 5 := by omega
  rw [htime] at ht
  simpa only [inputTape, outputTape, List.replicate_succ'] using ht

private theorem blanks_equiv (count : Nat) : ListEquiv (List.replicate count .blank) [] := by
  intro index
  induction count generalizing index with
  | zero => rfl
  | succ count ih => cases index with
    | zero => rfl
    | succ index => exact ih index

private theorem append_equiv (word : List Symbol) {a b : List Symbol} (h : ListEquiv a b) :
    ListEquiv (word ++ a) (word ++ b) := by
  intro index
  induction word generalizing index with
  | nil => exact h index
  | cons s word ih => cases index with
    | zero => rfl
    | succ index => exact ih index

/-- Clearing leaves only semantically invisible blanks beyond the master anchor. -/
theorem output_equiv (before : BitString) (old : Nat) (source : List Symbol) :
    TapeEquiv (outputTape before old source) (RetainedStart.copyTape before 0 source) := by
  have h := append_equiv ((before.map bitToSymbol).reverse ++ [.mark]) (blanks_equiv (old + 1))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h
  cases source <;> exact ⟨rfl, h, ListEquiv.refl _⟩

end PNP.TM.RemoteStateClear
