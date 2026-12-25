import PNP.TM.FramedSourceLoop

/-! Navigate a binary source segment between marked anchors. The two-state
machines retain every source bit and accept on the other mark, including for
an empty segment. The suffix after the far mark is completely arbitrary. -/

namespace PNP.TM.BinarySpan

open PNP.Strings SegmentScan FramedOutput FramedSourceLoop

def frame (word : BitString) (left : List Symbol) : List Symbol :=
  (word.map bitToSymbol).reverse ++ .mark :: left

def tape (word : BitString) (rest left : List Symbol) : Tape :=
  marked (word.map bitToSymbol ++ .mark :: rest) left

def inward : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def outward : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem inward_run (word : BitString) (rest left : List Symbol) :
    steps inward ⟨.running inward.start, tape word rest left⟩ (word.length + 2) =
      ⟨.halted .accept, marked rest (frame word left)⟩ := by
  have hs := step_right inward 0 .mark .mark (.running 1) left (word.map bitToSymbol ++ .mark :: rest) rfl
  have hw := scan_bits_right inward 1 word (.mark :: left) (.mark :: rest) (by intro b; cases b <;> rfl)
  have hh : steps inward ⟨.running 1, marked rest (frame word left)⟩ 1 =
      ⟨.halted .accept, marked rest (frame word left)⟩ := rfl
  have ht := chain (chain (j := 1) hs hw) hh
  have he : 1 + word.length + 1 = word.length + 2 := by omega
  rwa [he] at ht

theorem outward_run (word : BitString) (rest left : List Symbol) :
    steps outward ⟨.running outward.start, marked rest (frame word left)⟩ (word.length + 2) =
      ⟨.halted .accept, tape word rest left⟩ := by
  have hs := step_left outward 0 .mark .mark (.running 1) (frame word left) rest rfl
  have hw := scan_bits_left outward 1 word (.mark :: left) (.mark :: rest) (by intro b; cases b <;> rfl)
  have hh : steps outward ⟨.running 1, fromLeft (.mark :: left) (word.map bitToSymbol ++ .mark :: rest)⟩ 1 =
      ⟨.halted .accept, tape word rest left⟩ := rfl
  have ht := chain (chain (j := 1) hs hw) hh
  have he : 1 + word.length + 1 = word.length + 2 := by omega
  rwa [he] at ht

end PNP.TM.BinarySpan
