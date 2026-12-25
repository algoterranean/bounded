import PNP.TM.SegmentScan
import PNP.TM.TapeMirror

/-! Cross a fixed number of marked fields. Field lengths are tape data;
only the number of fields is in finite control. Empty fields are allowed. -/

namespace PNP.TM.FixedFrameScan

open SegmentScan

def word : List (List Symbol) → List Symbol
  | [] => []
  | field :: fields => .mark :: (field ++ word fields)

def Clean (fields : List (List Symbol)) : Prop :=
  ∀ field ∈ fields, ∀ s ∈ field, s ≠ .mark

def leftMachine (count : Nat) : TM (count + 1) where
  start := ⟨count, by omega⟩
  transition := fun q s =>
    if s = .mark then
      if h : q.val = 0 then ⟨.halted .accept, s, .stay⟩
      else ⟨.running ⟨q.val - 1, by omega⟩, s, .left⟩
    else ⟨.running q, s, .left⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem left_exact (count : Nat) (fields : List (List Symbol))
    (older data : List Symbol) (hlen : fields.length ≤ count) (hc : Clean fields) :
    steps (leftMachine count) ⟨.running ⟨fields.length, by omega⟩,
      fromLeft (word fields ++ .mark :: older) data⟩ ((word fields).length + 1) =
      ⟨.halted .accept, fromLeft (.mark :: older) ((word fields).reverse ++ data)⟩ := by
  induction fields generalizing data with
  | nil => rfl
  | cons field fields ih =>
    have hlen' : fields.length ≤ count := by simp only [List.length_cons] at hlen; omega
    have h0 := step_fromLeft (leftMachine count) ⟨(field :: fields).length, by omega⟩
      .mark .mark (.running ⟨fields.length, by omega⟩)
      (field ++ (word fields ++ .mark :: older)) data (by
        simp [leftMachine, List.length_cons])
    have h1 := scan_left (leftMachine count) ⟨fields.length, by omega⟩ id field
      (word fields ++ .mark :: older) (.mark :: data) (by
        intro s hs
        simp [leftMachine, hc field (List.mem_cons_self ..) s hs])
    have h2 := ih (field.reverse ++ .mark :: data) hlen'
      (fun f hf => hc f (List.mem_cons_of_mem field hf))
    simp only [List.map_id] at h1
    have ht := chain (chain (j := 1) h0 h1) h2
    simpa [word, List.append_assoc, List.reverse_cons, List.reverse_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

def rightMachine (count : Nat) : TM (count + 1) := TapeMirror.machine (leftMachine count)

theorem right_exact (count : Nat) (fields : List (List Symbol))
    (older data : List Symbol) (hlen : fields.length ≤ count) (hc : Clean fields) :
    steps (rightMachine count) ⟨.running ⟨fields.length, by omega⟩,
      fromRight data (word fields ++ .mark :: older)⟩ ((word fields).length + 1) =
      ⟨.halted .accept, fromRight ((word fields).reverse ++ data) (.mark :: older)⟩ := by
  have ht := congrArg TapeMirror.config (left_exact count fields older data hlen hc)
  rw [← TapeMirror.steps] at ht
  cases fields <;> simpa [rightMachine, word, fromLeft, fromRight,
    TapeMirror.config, TapeMirror.tape] using ht

end PNP.TM.FixedFrameScan
