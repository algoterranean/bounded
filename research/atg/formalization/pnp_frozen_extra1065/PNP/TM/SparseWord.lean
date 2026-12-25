import PNP.TM.BinaryCopy

/-! A finite source containing bits and erased cells, but no internal marks.
The source span and the number of copied bits are separate measurements. -/

namespace PNP.TM.SparseWord

open PNP.Strings SegmentScan

abbrev Word := List (Option Bool)

def symbol : Option Bool → Symbol
  | none => .blank
  | some b => bitToSymbol b

def bits (word : Word) : BitString := word.filterMap id

@[simp] theorem bits_nil : bits [] = [] := rfl
@[simp] theorem bits_none (word : Word) : bits (none :: word) = bits word := rfl
@[simp] theorem bits_some (b : Bool) (word : Word) : bits (some b :: word) = b :: bits word := rfl
@[simp] theorem bits_append (a b : Word) : bits (a ++ b) = bits a ++ bits b := by
  simp [bits]
@[simp] theorem bits_reverse (word : Word) : bits word.reverse = (bits word).reverse := by
  simp [bits]

theorem bits_length_le (word : Word) : (bits word).length ≤ word.length := by
  induction word with
  | nil => simp
  | cons a word ih => cases a <;> simp_all <;> omega

theorem scan_right (M : TM n) (q : Fin n) (word : Word) (left rest : List Symbol)
    (h : ∀ a, M.transition q (symbol a) = ⟨.running q, symbol a, .right⟩) :
    steps M ⟨.running q, fromRight left (word.map symbol ++ rest)⟩ word.length =
      ⟨.running q, fromRight ((word.map symbol).reverse ++ left) rest⟩ := by
  simpa using SegmentScan.scan_right M q id (word.map symbol) left rest (by
    intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; exact h a)

theorem scan_left (M : TM n) (q : Fin n) (word : Word) (left rest : List Symbol)
    (h : ∀ a, M.transition q (symbol a) = ⟨.running q, symbol a, .left⟩) :
    steps M ⟨.running q, fromLeft ((word.map symbol).reverse ++ left) rest⟩ word.length =
      ⟨.running q, fromLeft left (word.map symbol ++ rest)⟩ := by
  simpa using SegmentScan.scan_left M q id (word.map symbol).reverse left rest (by
    intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); exact h a)

end PNP.TM.SparseWord
