import PNP.TM.FixedFrameScan
import PNP.TM.UnaryFieldOutput

/-! Navigation through a fixed number of arbitrary mark-free fields. Binary
words and blank padding are allowed inside a field. The actual scanner crosses
each cell, preserves both frames, and returns to its original marked anchor. -/

namespace PNP.TM.MarkedFieldOutput

open SegmentScan FixedFrameScan

def data : List (List Symbol) → List Symbol → List Symbol
  | [], rest => rest
  | field :: fields, rest => field ++ .mark :: data fields rest

def tape (fields : List (List Symbol)) (rest left : List Symbol) : Tape :=
  FramedSourceLoop.marked (data fields rest) left

def frame : List (List Symbol) → List Symbol → List Symbol
  | [], left => left
  | field :: fields, left => frame fields (field.reverse ++ .mark :: left)

def volume (fields : List (List Symbol)) : Nat := (fields.map List.length).sum

theorem word_data (fields : List (List Symbol)) (rest : List Symbol) :
    word fields ++ .mark :: rest = .mark :: data fields rest := by
  induction fields with
  | nil => rfl
  | cons field fields ih => simp only [word, data, List.cons_append, List.append_assoc, ih]

theorem frame_word (fields : List (List Symbol)) (left : List Symbol) :
    frame fields left = (word fields).reverse ++ left := by
  induction fields generalizing left with
  | nil => rfl
  | cons field fields ih =>
      simp only [frame, ih, word, List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]

theorem word_length (fields : List (List Symbol)) :
    (word fields).length = volume fields + fields.length := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
      simp only [word, List.length_cons, List.length_append, volume, List.map_cons, List.sum_cons] at *
      omega

theorem forward_run (fields : List (List Symbol)) (rest left : List Symbol) (hc : Clean fields) :
    steps (rightMachine fields.length)
      ⟨.running (rightMachine fields.length).start, tape fields rest left⟩
      (volume fields + fields.length + 1) =
      ⟨.halted .accept, FramedSourceLoop.marked rest (frame fields left)⟩ := by
  have h := right_exact fields.length fields rest left (by omega) hc
  simpa only [word_data, word_length, frame_word, tape, FramedSourceLoop.marked] using h

theorem data_append (before after : List (List Symbol)) (rest : List Symbol) :
    data (before ++ after) rest = data before (data after rest) := by
  induction before with
  | nil => rfl
  | cons field fields ih => simp only [List.cons_append, data, ih]

theorem inward_run (field rest left : List Symbol) (hc : ∀ s ∈ field, s ≠ .mark) :
    steps (rightMachine 1) ⟨.running (rightMachine 1).start, tape [field] rest left⟩
      (field.length + 2) =
      ⟨.halted .accept, FramedSourceLoop.marked rest (field.reverse ++ .mark :: left)⟩ := by
  have h := right_exact 1 [field] rest left (by simp only [List.length_cons, List.length_nil]; omega) (by
    intro f hf; simp only [List.mem_singleton] at hf; subst f; exact hc)
  simpa only [word, tape, data, FramedSourceLoop.marked, List.append_nil,
    List.reverse_cons, List.reverse_nil, List.reverse_append, List.singleton_append,
    List.cons_append, List.nil_append, List.append_assoc, List.length_cons, List.length_append,
    List.length_nil, Nat.add_assoc, Nat.one_add] using h

theorem outward_run (field rest left : List Symbol) (hc : ∀ s ∈ field, s ≠ .mark) :
    steps (leftMachine 1) ⟨.running (leftMachine 1).start,
      FramedSourceLoop.marked rest (field.reverse ++ .mark :: left)⟩ (field.length + 2) =
      ⟨.halted .accept, tape [field] rest left⟩ := by
  have h := left_exact 1 [field.reverse] left rest (by simp only [List.length_cons, List.length_nil]; omega) (by
    intro f hf; simp only [List.mem_singleton] at hf; subst f
    intro s hs; exact hc s (List.mem_reverse.mp hs))
  simpa only [word, tape, data, FramedSourceLoop.marked, fromLeft, fromRight, List.append_nil,
    List.reverse_cons, List.reverse_nil, List.reverse_append, List.reverse_reverse, List.singleton_append,
    List.cons_append, List.nil_append, List.append_assoc, List.length_cons, List.length_append, List.length_reverse,
    List.length_nil, Nat.add_assoc, Nat.one_add] using h

def backwardSize : Nat → Nat
  | 0 => 1
  | depth+1 => backwardSize depth+2

def backward : (depth : Nat) → TM (backwardSize depth)
  | 0 => ⟨fun _ s => ⟨.halted .accept,s,.stay⟩,⟨0,by decide⟩⟩
  | depth+1 => seq (backward depth) (leftMachine 1)

/-- Return through the same preserved fields after an inner operation. Only
the number of delimiters is compiled; field contents are scanned physically. -/
theorem backward_run (fields : List (List Symbol)) (rest left : List Symbol) (hc : Clean fields) :
    ∃ k, k ≤ volume fields+2*fields.length+1 ∧
      steps (backward fields.length) ⟨.running (backward fields.length).start,
        FramedSourceLoop.marked rest (frame fields left)⟩ k =
        ⟨.halted .accept,tape fields rest left⟩ := by
  induction fields generalizing left with
  | nil => exact ⟨1,by simp [volume],rfl⟩
  | cons field fields ih =>
      obtain ⟨a, ha, ht⟩ := ih (field.reverse ++ .mark :: left)
        (fun f hf => hc f (List.mem_cons_of_mem field hf))
      have hu := outward_run field (data fields rest) left (hc field (List.mem_cons_self ..))
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs (backward fields.length) (leftMachine 1)
        _ _ _ a (field.length+2) .accept ht hu
      exact ⟨k,by simp only [volume,List.map_cons,List.sum_cons,List.length_cons] at *; omega,hr⟩

def through (M : TM n) : (depth : Nat) → TM (UnaryFieldOutput.size n depth)
  | 0 => M
  | depth + 1 => seq (rightMachine 1) (seq (through M depth) (leftMachine 1))

theorem through_run (M : TM n) (fields : List (List Symbol)) (before after left : List Symbol)
    (k : Nat) (hc : Clean fields)
    (h : steps M ⟨.running M.start, FramedSourceLoop.marked before (frame fields left)⟩ k =
      ⟨.halted .accept, FramedSourceLoop.marked after (frame fields left)⟩) :
    ∃ j, j ≤ k + 2 * volume fields + 4 * fields.length ∧
      steps (through M fields.length) ⟨.running (through M fields.length).start, tape fields before left⟩ j =
        ⟨.halted .accept, tape fields after left⟩ := by
  induction fields generalizing left with
  | nil => exact ⟨k, by simp [volume], h⟩
  | cons field fields ih =>
      have hfield := hc field (List.mem_cons_self ..)
      obtain ⟨a, ha, ht⟩ := ih (field.reverse ++ .mark :: left)
        (fun f hf => hc f (List.mem_cons_of_mem field hf)) h
      obtain ⟨b, hb, hu⟩ := seq_bounded_runs (through M fields.length) (leftMachine 1) _ _ _
        a (field.length + 2) .accept ht (outward_run field (data fields after) left hfield)
      obtain ⟨j, hj, hr⟩ := seq_bounded_runs (rightMachine 1) (seq (through M fields.length) (leftMachine 1))
        _ _ _ (field.length + 2) b .accept (inward_run field (data fields before) left hfield) hu
      exact ⟨j, by simp only [volume, List.map_cons, List.sum_cons, List.length_cons] at *; omega, hr⟩

def unary (fields : List Nat) : List (List Symbol) := fields.map (fun n => List.replicate n .one)

theorem clean_append {before after : List (List Symbol)} (hb : Clean before) (ha : Clean after) :
    Clean (before ++ after) := by
  intro f hf; rcases List.mem_append.mp hf with hf | hf
  · exact hb f hf
  · exact ha f hf

theorem unary_append (before after : List Nat) : unary (before ++ after) = unary before ++ unary after :=
  List.map_append

theorem unary_length (fields : List Nat) : (unary fields).length = fields.length := List.length_map _

theorem volume_append (before after : List (List Symbol)) : volume (before ++ after) = volume before + volume after := by
  simp only [volume, List.map_append, List.sum_append_nat]

theorem volume_cons (field : List Symbol) (fields : List (List Symbol)) :
    volume (field :: fields) = field.length + volume fields := rfl

theorem unary_clean (fields : List Nat) : Clean (unary fields) := by
  intro f hf s hs
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hf
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
  decide

theorem unary_volume (fields : List Nat) : volume (unary fields) = fields.sum := by
  induction fields with
  | nil => rfl
  | cons n fields ih => simpa only [unary, List.map_cons, volume, List.length_replicate, List.sum_cons] using congrArg (n + ·) ih

theorem unary_data (fields : List Nat) (index : Nat) (word : PNP.Strings.BitString)
    (capacity : Nat) (right : List Symbol) :
    data (unary fields) (RemoteAdd.suffix index word capacity right) =
      UnaryFieldOutput.data fields index word capacity right := by
  induction fields with
  | nil => rfl
  | cons n fields ih =>
      change List.replicate n .one ++ .mark :: data (unary fields) _ = _
      rw [ih]; rfl

theorem unary_tape (fields : List Nat) (index : Nat) (word : PNP.Strings.BitString)
    (capacity : Nat) (left right : List Symbol) :
    tape (unary fields) (RemoteAdd.suffix index word capacity right) left =
      UnaryFieldOutput.tape fields index word capacity left right := by
  simp only [tape, unary_data, UnaryFieldOutput.tape]

end PNP.TM.MarkedFieldOutput
