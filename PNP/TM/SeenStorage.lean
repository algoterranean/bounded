import PNP.TM.SeenCounter
import PNP.TM.LiteralIndexClear

/-! Allocate and erase the seen field in the blank exterior to the right
of the formula. The assignment anchor, all input data, and older workspace
are preserved. Erasure accounts for explicitly stored trailing blanks. -/
namespace PNP.TM.SeenStorage

open PNP.Strings SegmentScan Tape

def body (assignment : BitString) (formula tail : List Symbol) : List Symbol :=
  assignment.map bitToSymbol ++ .mark :: (formula ++ .mark :: tail)

def machine (erase : Bool) : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.running 2, s, .right⟩
    | 2, .mark => ⟨.running 3, s, .right⟩
    | 2, s => ⟨.running 2, s, .right⟩
    | 3, .one => if erase then ⟨.running 3, .blank, .right⟩ else ⟨.halted .reject, s, .stay⟩
    | 3, .mark => if erase then ⟨.running 4, .blank, .left⟩ else ⟨.halted .reject, s, .stay⟩
    | 3, .blank => if erase then ⟨.halted .reject, s, .stay⟩ else ⟨.running 4, .mark, .left⟩
    | 4, .blank => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.running 5, s, .left⟩
    | 5, .mark => ⟨.running 6, s, .left⟩
    | 5, s => ⟨.running 5, s, .left⟩
    | 6, .zero | 6, .one => ⟨.running 6, s, .left⟩
    | 6, .mark => ⟨.halted .accept, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def back (assignment : BitString) (formula older : List Symbol) : List Symbol :=
  .mark :: (formula.reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older))

theorem enter (erase : Bool) (assignment : BitString) (formula : List Symbol)
    (hf : ∀ s ∈ formula, s ≠ .mark) (older tail : List Symbol) :
    steps (machine erase) ⟨.running (machine erase).start, fromRight older (.mark :: body assignment formula tail)⟩
      (assignment.length + formula.length + 3) = ⟨.running 3, fromRight (back assignment formula older) tail⟩ := by
  have h0 := step_right (machine erase) 0 .mark .mark (.running 1) older (body assignment formula tail) rfl
  have h1 := scan_right (machine erase) 1 id (assignment.map bitToSymbol) (.mark :: older)
    (.mark :: (formula ++ .mark :: tail)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.length_map, List.map_id] at h1
  have h2 := step_right (machine erase) 1 .mark .mark (.running 2)
    ((assignment.map bitToSymbol).reverse ++ .mark :: older) (formula ++ .mark :: tail) rfl
  have h3 := scan_right (machine erase) 2 id formula (.mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older))
    (.mark :: tail) (by intro s hs; have hm := hf s hs; cases s <;> simp_all [machine])
  simp only [List.map_id] at h3
  have h4 := step_right (machine erase) 2 .mark .mark (.running 3)
    (formula.reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older)) tail rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) (j := 1) h4
  rwa [show 1 + assignment.length + 1 + formula.length + 1 = assignment.length + formula.length + 3 by omega] at h

theorem return_run (erase : Bool) (assignment : BitString) (formula : List Symbol)
    (hf : ∀ s ∈ formula, s ≠ .mark) (older tail : List Symbol) :
    steps (machine erase) ⟨.running 4, fromLeft (back assignment formula older) tail⟩
      (formula.length + assignment.length + 3) =
      ⟨.halted .accept, fromRight older (.mark :: body assignment formula tail)⟩ := by
  have h0 := step_fromLeft (machine erase) 4 .mark .mark (.running 5)
    (formula.reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older)) tail rfl
  have h1 := scan_left (machine erase) 5 id formula.reverse
    (.mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older)) (.mark :: tail) (by
      intro s hs; have hm := hf s (List.mem_reverse.mp hs); cases s <;> simp_all [machine])
  simp only [List.length_reverse, List.map_id, List.reverse_reverse] at h1
  have h2 := step_fromLeft (machine erase) 5 .mark .mark (.running 6)
    ((assignment.map bitToSymbol).reverse ++ .mark :: older) (formula ++ .mark :: tail) rfl
  have h3 := scan_left (machine erase) 6 id (assignment.map bitToSymbol).reverse (.mark :: older)
    (.mark :: (formula ++ .mark :: tail)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h3
  have h4 : steps (machine erase) ⟨.running 6, fromLeft (.mark :: older) (body assignment formula tail)⟩ 1 =
      ⟨.halted .accept, fromRight older (.mark :: body assignment formula tail)⟩ := rfl
  have h := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4
  rwa [show 1 + formula.length + 1 + assignment.length + 1 = formula.length + assignment.length + 3 by omega] at h

theorem seed (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark) (older : List Symbol) :
    steps (machine false) ⟨.running (machine false).start, fromRight older (.mark :: body assignment formula [])⟩
      (2 * (assignment.length + formula.length) + 7) =
      ⟨.halted .accept, SeenCounter.layout assignment formula 0 0 older⟩ := by
  have h0 := enter false assignment formula hf older []
  have h1 : steps (machine false) ⟨.running 3, fromRight (back assignment formula older) []⟩ 1 =
      ⟨.running 4, fromLeft (back assignment formula older) [.mark]⟩ := rfl
  have h := chain (chain h0 h1) (return_run false assignment formula hf older [.mark])
  rwa [show assignment.length + formula.length + 3 + 1 + (formula.length + assignment.length + 3) =
    2 * (assignment.length + formula.length) + 7 by omega] at h

theorem clear (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (seen : Nat) (older : List Symbol) :
    steps (machine true) ⟨.running (machine true).start, SeenCounter.layout assignment formula 0 seen older⟩
      (2 * (assignment.length + formula.length + seen) + 7) =
      ⟨.halted .accept, fromRight older (.mark :: body assignment formula (List.replicate (seen + 1) .blank))⟩ := by
  have h0 := enter true assignment formula hf older (List.replicate seen .one ++ [.mark])
  have h1 := scan_right (machine true) 3 (fun _ => .blank) (List.replicate seen .one) (back assignment formula older)
    [.mark] (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_replicate, List.reverse_replicate] at h1
  have h2 := step_left (machine true) 3 .mark .blank (.running 4)
    (List.replicate seen .blank ++ back assignment formula older) [] rfl
  have h3 := scan_left (machine true) 4 id (List.replicate seen .blank) (back assignment formula older) [.blank]
    (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, ← List.replicate_succ'] at h3
  have h := chain (chain (chain (chain h0 h1) (j := 1) h2) h3)
    (return_run true assignment formula hf older (List.replicate (seen + 1) .blank))
  rwa [show assignment.length + formula.length + 3 + seen + 1 + seen + (formula.length + assignment.length + 3) =
    2 * (assignment.length + formula.length + seen) + 7 by omega] at h

theorem clear_equiv (assignment : BitString) (formula : List Symbol) (seen : Nat) (older : List Symbol) :
    TapeEquiv (fromRight older (.mark :: body assignment formula (List.replicate (seen + 1) .blank)))
      (fromRight older (.mark :: body assignment formula [])) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  simpa only [body, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
    LiteralIndexClear.append_blanks_equiv (body assignment formula []) (seen + 1)

end PNP.TM.SeenStorage
