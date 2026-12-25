import PNP.TM.ClockField

/-! Return from a validated final clock to the copied binary input. The
copy's end mark becomes a blank, so `readOutput` reads exactly that input. -/

namespace PNP.TM.SavedInputReturn

open PNP.Strings SegmentScan

def machine : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .blank => ⟨.running 1, .blank, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.running 3, .mark, .left⟩
    | 3, .blank => ⟨.running 3, .blank, .left⟩
    | 3, .mark => ⟨.running 4, .blank, .left⟩
    | 4, .zero | 4, .one => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def outputTape (bits : BitString) (clock : Nat) (older : List Symbol) : Tape :=
  fromRight (.mark :: older) (bits.map bitToSymbol ++ .blank ::
    (List.replicate bits.length .blank ++ .mark :: (List.replicate clock .one ++ [.mark, .blank])))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem return_exact (bits : BitString) (clock : Nat) (older : List Symbol) :
    steps machine ⟨.running machine.start, BitStringField.inputTape []
      (StateBound.sourceFrame clock (BitStringField.nextFrame bits older))⟩ (2 * bits.length + clock + 5) =
      ⟨.halted .accept, outputTape bits clock older⟩ := by
  let saved := (bits.map bitToSymbol).reverse ++ .mark :: older
  let gap := List.replicate bits.length Symbol.blank
  have h0 : steps machine ⟨.running machine.start, BitStringField.inputTape []
      (StateBound.sourceFrame clock (BitStringField.nextFrame bits older))⟩ 2 =
      ⟨.running 2, fromLeft (List.replicate clock .one ++ .mark :: (gap ++ .mark :: saved)) [.mark, .blank]⟩ := by
    cases clock <;> rfl
  have hc := scan_left machine 2 id (List.replicate clock .one) (.mark :: (gap ++ .mark :: saved)) [.mark, .blank] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h1 := step_fromLeft machine 2 .mark .mark (.running 3) (gap ++ .mark :: saved)
    (List.replicate clock .one ++ [.mark, .blank]) rfl
  have hg := scan_left machine 3 id gap (.mark :: saved) (.mark :: (List.replicate clock .one ++ [.mark, .blank])) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 := step_fromLeft machine 3 .mark .blank (.running 4) saved
    (gap ++ .mark :: (List.replicate clock .one ++ [.mark, .blank])) rfl
  have hb := scan_left machine 4 id (bits.map bitToSymbol).reverse (.mark :: older)
    (.blank :: (gap ++ .mark :: (List.replicate clock .one ++ [.mark, .blank]))) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have he := step_right machine 4 .mark .mark (.halted .accept) older
    (bits.map bitToSymbol ++ .blank :: (gap ++ .mark :: (List.replicate clock .one ++ [.mark, .blank]))) rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hc
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, gap] at hg
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at hb
  have ht := chain (chain (chain (chain (chain (chain h0 hc) (k := 1) h1) hg) (k := 1) h2) hb) (k := 1) he
  have htime : 2 + clock + 1 + bits.length + 1 + bits.length + 1 = 2 * bits.length + clock + 5 := by omega
  rwa [htime] at ht

theorem output (bits : BitString) (clock : Nat) (older : List Symbol) :
    readOutput (outputTape bits clock older) = some bits := by
  have heq : (outputTape bits clock older).head :: (outputTape bits clock older).right = bits.map bitToSymbol ++ .blank ::
      (List.replicate bits.length .blank ++ .mark :: (List.replicate clock .one ++ [.mark, .blank])) := by cases bits <;> rfl
  rw [readOutput, heq]
  exact readBits_map_blank bits _

theorem output_left (bits : BitString) (clock : Nat) (older : List Symbol) :
    (outputTape bits clock older).left = .mark :: older := by cases bits <;> rfl

theorem output_keepsFrames (bits : BitString) (clock : Nat) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (outputTape bits clock older) := by
  refine ⟨[], bits.map bitToSymbol ++ .blank :: (List.replicate bits.length .blank ++
    .mark :: (List.replicate clock .one ++ [.mark])), output_left bits clock older, ?_⟩
  cases bits <;> simp [outputTape, fromRight, List.append_assoc]

theorem output_span (bits : BitString) (clock : Nat) (older : List Symbol) :
    tapeSpan (outputTape bits clock older) = 2 * bits.length + clock + older.length + 5 := by
  cases bits <;> simp [outputTape, fromRight, tapeSpan] <;> omega

end PNP.TM.SavedInputReturn
