import PNP.TM.TapeMirror
import PNP.TM.SegmentScan
import PNP.TM.Encoding

/-!
# Slide a marked binary block past an arbitrary tape symbol

The 26-state rightward machine swaps `mark | word | mark` with its immediate
right neighbor. Only the binary word is scanned. The neighbor may be any
symbol, including a mark, and both exterior frames are arbitrary. The mirror
provides the corresponding leftward machine. No tape cell is allocated.
-/

namespace PNP.TM.BinaryBlockSwap

open PNP.Strings SegmentScan

def carry (s : Symbol) (phase : Fin 6) : Fin 26 :=
  ⟨2 + 6 * Encoding.encodeSymbol s + phase.val, by have := Encoding.encodeSymbol_lt s; omega⟩

def machine : TM 26 where
  start := 0
  transition := fun q s => match q.val with
    | 0 => if s = .mark then ⟨.running 1, .mark, .right⟩ else ⟨.halted .reject, s, .stay⟩
    | 1 => ⟨.running (carry s 0), .mark, .left⟩
    | v + 2 =>
      let saved := (Encoding.decodeSymbol (v / 6)).getD .blank
      match v % 6, s with
      | 0, .mark => ⟨.running (carry saved 1), .mark, .left⟩
      | 1, .zero => ⟨.running (carry saved 2), .mark, .right⟩
      | 1, .one => ⟨.running (carry saved 3), .mark, .right⟩
      | 1, .mark => ⟨.running (carry saved 4), saved, .right⟩
      | 2, .mark => ⟨.running (carry saved 0), .zero, .left⟩
      | 3, .mark => ⟨.running (carry saved 0), .one, .left⟩
      | 4, .mark => ⟨.running (carry saved 5), .mark, .right⟩
      | 5, .zero | 5, .one => ⟨.running (carry saved 5), s, .right⟩
      | 5, .mark => ⟨.halted .accept, .mark, .stay⟩
      | _, _ => ⟨.halted .reject, s, .stay⟩

def rightTape (word : BitString) (left right : List Symbol) : Tape :=
  fromRight ((word.map bitToSymbol).reverse ++ .mark :: left) (.mark :: right)

def leftTape (word : BitString) (left right : List Symbol) : Tape :=
  fromRight left (.mark :: (word.map bitToSymbol ++ .mark :: right))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

/-- The temporary mark moves left through the binary block. Each swap takes
    three transitions; arbitrary symbols outside that block are not scanned. -/
theorem ripple (saved : Symbol) (word : BitString) (left right : List Symbol) :
    steps machine ⟨.running (carry saved 0), fromRight (word.map bitToSymbol ++ left) (.mark :: right)⟩
      (3 * word.length) =
      ⟨.running (carry saved 0), fromRight left (.mark :: ((word.map bitToSymbol).reverse ++ right))⟩ := by
  induction word generalizing right with
  | nil => rfl
  | cons b word ih =>
    have h0 : steps machine
        ⟨.running (carry saved 0), fromRight (bitToSymbol b :: (word.map bitToSymbol ++ left)) (.mark :: right)⟩ 3 =
        ⟨.running (carry saved 0), fromRight (word.map bitToSymbol ++ left) (.mark :: bitToSymbol b :: right)⟩ := by
      cases saved <;> cases b <;> rfl
    have ht := chain h0 (ih (bitToSymbol b :: right))
    have htime : 3 + 3 * word.length = 3 * (b :: word).length := by simp; omega
    simpa only [htime, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using ht

theorem right_exact (word : BitString) (s : Symbol) (left right : List Symbol) :
    steps machine ⟨.running machine.start, rightTape word left (s :: right)⟩ (4 * word.length + 6) =
      ⟨.halted .accept, rightTape word (s :: left) right⟩ := by
  have h0 : steps machine ⟨.running machine.start, rightTape word left (s :: right)⟩ 2 =
      ⟨.running (carry s 0), fromRight ((word.map bitToSymbol).reverse ++ .mark :: left) (.mark :: .mark :: right)⟩ := by
    cases s <;> rfl
  have h1 := ripple s word.reverse (.mark :: left) (.mark :: right)
  simp only [List.map_reverse, List.reverse_reverse, List.length_reverse] at h1
  have h2 : steps machine
      ⟨.running (carry s 0), fromRight (.mark :: left) (.mark :: (word.map bitToSymbol ++ .mark :: right))⟩ 3 =
      ⟨.running (carry s 5), fromRight (.mark :: s :: left) (word.map bitToSymbol ++ .mark :: right)⟩ := by
    cases s <;> cases word <;> rfl
  have h3 := scan_right machine (carry s 5) id (word.map bitToSymbol) (.mark :: s :: left) (.mark :: right) (by
    intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; cases s <;> cases b <;> rfl)
  have h4 : step machine ⟨.running (carry s 5), rightTape word (s :: left) right⟩ =
      ⟨.halted .accept, rightTape word (s :: left) right⟩ := by cases s <;> rfl
  simp only [List.map_id, List.length_map] at h3
  have ht := chain (chain (chain (chain h0 h1) h2) h3) (k := 1) h4
  have htime : 2 + 3 * word.length + 3 + word.length + 1 = 4 * word.length + 6 := by omega
  rwa [htime] at ht

def leftMachine : TM 26 := TapeMirror.machine machine

theorem left_exact (word : BitString) (s : Symbol) (left right : List Symbol) :
    steps leftMachine ⟨.running leftMachine.start, leftTape word (s :: left) right⟩ (4 * word.length + 6) =
      ⟨.halted .accept, leftTape word left (s :: right)⟩ := by
  have hm := TapeMirror.steps machine ⟨.running machine.start, rightTape word.reverse right (s :: left)⟩
    (4 * word.reverse.length + 6)
  rw [right_exact] at hm
  simpa only [List.length_reverse, rightTape, leftTape, List.map_reverse, List.reverse_reverse,
    TapeMirror.config, TapeMirror.tape, fromRight, leftMachine] using hm

end PNP.TM.BinaryBlockSwap
