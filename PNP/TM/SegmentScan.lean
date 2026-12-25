import PNP.TM.Execution

/-! Exact step counts for scanning a finite tape segment with fixed control.
The write function may erase or replace scanned symbols. -/

namespace PNP.TM.SegmentScan

def fromRight (left : List Symbol) : List Symbol → Tape
  | [] => ⟨left, .blank, []⟩
  | s :: rest => ⟨left, s, rest⟩

def fromLeft : List Symbol → List Symbol → Tape
  | [], right => ⟨[], .blank, right⟩
  | s :: rest, right => ⟨rest, s, right⟩

theorem step_right (M : TM n) (q : Fin n) (s w : Symbol) (state : MachineState n)
    (left rest : List Symbol) (h : M.transition q s = ⟨state, w, .right⟩) :
    step M ⟨.running q, fromRight left (s :: rest)⟩ =
      ⟨state, fromRight (w :: left) rest⟩ := by
  cases rest <;> simp [step, fromRight, Tape.read, h, Tape.write, applyMove, Tape.moveRight]

theorem step_left (M : TM n) (q : Fin n) (s w : Symbol) (state : MachineState n)
    (left rest : List Symbol) (h : M.transition q s = ⟨state, w, .left⟩) :
    step M ⟨.running q, fromRight left (s :: rest)⟩ =
      ⟨state, fromLeft left (w :: rest)⟩ := by
  cases left <;> simp [step, fromRight, fromLeft, Tape.read, h, Tape.write, applyMove, Tape.moveLeft]

theorem step_fromLeft (M : TM n) (q : Fin n) (s w : Symbol) (state : MachineState n)
    (left rest : List Symbol) (h : M.transition q s = ⟨state, w, .left⟩) :
    step M ⟨.running q, fromLeft (s :: left) rest⟩ =
      ⟨state, fromLeft left (w :: rest)⟩ :=
  step_left M q s w state left rest h

theorem scan_right (M : TM n) (q : Fin n) (write : Symbol → Symbol)
    (word left rest : List Symbol)
    (h : ∀ s ∈ word, M.transition q s = ⟨.running q, write s, .right⟩) :
    steps M ⟨.running q, fromRight left (word ++ rest)⟩ word.length =
      ⟨.running q, fromRight ((word.map write).reverse ++ left) rest⟩ := by
  induction word generalizing left with
  | nil => rfl
  | cons s word ih =>
      rw [List.length_cons, Nat.add_comm word.length 1, steps_add]
      change steps M (step M ⟨.running q, fromRight left (s :: (word ++ rest))⟩) word.length = _
      rw [step_right M q s (write s) (.running q) left (word ++ rest)
        (h s (List.mem_cons_self ..))]
      simpa [List.map_cons, List.reverse_cons, List.append_assoc] using
        ih (write s :: left) (fun t ht => h t (List.mem_cons_of_mem s ht))

theorem scan_left (M : TM n) (q : Fin n) (write : Symbol → Symbol)
    (word left rest : List Symbol)
    (h : ∀ s ∈ word, M.transition q s = ⟨.running q, write s, .left⟩) :
    steps M ⟨.running q, fromLeft (word ++ left) rest⟩ word.length =
      ⟨.running q, fromLeft left ((word.map write).reverse ++ rest)⟩ := by
  induction word generalizing rest with
  | nil => rfl
  | cons s word ih =>
      rw [List.length_cons, Nat.add_comm word.length 1, steps_add]
      change steps M (step M ⟨.running q, fromLeft (s :: (word ++ left)) rest⟩) word.length = _
      rw [step_fromLeft M q s (write s) (.running q) (word ++ left) rest
        (h s (List.mem_cons_self ..))]
      simpa [List.map_cons, List.reverse_cons, List.append_assoc] using
        ih (write s :: rest) (fun t ht => h t (List.mem_cons_of_mem s ht))

end PNP.TM.SegmentScan
