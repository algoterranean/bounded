import PNP.TM.FramedOutput
import PNP.TM.CleanTransducer
import PNP.TM.FramedFor

/-! A reserved trailing blank block and the implicit blank end of the tape
represent the same physical tape. These lemmas apply only when no nonblank
right frame follows the output. They do not erase or move existing workspace. -/

namespace PNP.TM.FramedOutput

open PNP.Strings Tape

theorem blanks_equiv (count : Nat) : ListEquiv (List.replicate count .blank) [] := by
  intro index
  induction count generalizing index with
  | zero => rfl
  | succ count ih => cases index with
    | zero => rfl
    | succ index => exact ih index

theorem append_equiv (front : List Symbol) {a b : List Symbol} (h : ListEquiv a b) :
    ListEquiv (front ++ a) (front ++ b) := by
  induction front with
  | nil => exact h
  | cons s front ih =>
      intro index
      cases index with
      | zero => rfl
      | succ index => exact ih index

theorem trailing_blanks_equiv (front : List Symbol) (count : Nat) :
    ListEquiv (front ++ List.replicate count .blank) front := by
  simpa using append_equiv front (blanks_equiv count)

theorem layout_blank_tail (index : Nat) (word : BitString) (spare : Nat) (leftFrame : List Symbol) :
    TapeEquiv (layout index word spare leftFrame []) (layout index word 0 leftFrame []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have hs := trailing_blanks_equiv (List.replicate index .one ++ .mark :: word.map bitToSymbol) spare
  simpa [layout, SegmentScan.fromRight, List.append_assoc] using hs

end PNP.TM.FramedOutput

namespace PNP.TM.FramedFor

open PNP.Strings Tape FramedOutput

theorem input_blank_tail (count index : Nat) (word : BitString)
    (capacity : Nat) (leftFrame : List Symbol) :
    TapeEquiv (inputTape count index word capacity leftFrame [])
      (inputTape count index word 0 leftFrame []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have hs := trailing_blanks_equiv (List.replicate count .one ++ .mark ::
    (List.replicate index .one ++ .mark :: word.map bitToSymbol)) capacity
  simpa [inputTape, SegmentScan.fromRight, List.append_assoc] using hs

end PNP.TM.FramedFor
