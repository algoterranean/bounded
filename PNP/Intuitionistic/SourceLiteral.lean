import PNP.Intuitionistic.CNFEncoding
import PNP.TM.RemoteLoad

/-!
# Temporarily expose a frozen source literal as a unary register

The source begins with the exact `01`/`10`, unary index, `0` literal encoding.
It is followed by the selector and destination workspace, then binary output.
The four-state preparation machine validates the sign tag and replaces the
second tag bit and index terminator with marks. The two-state restoration
machine puts those bits back and restores the original source cursor.
-/

namespace PNP.Intuitionistic.SATArithmetic.SourceLiteral

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.TM.Tape PNP.Problems

def tail (selector old : Nat) (word : BitString) (capacity : Nat) (rightFrame : List Symbol) : List Symbol :=
  List.replicate selector .one ++ .mark :: RemoteAdd.suffix old word capacity rightFrame

def inputTape (positive : Bool) (index selector old : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight leftFrame (bitToSymbol (!positive) :: bitToSymbol positive ::
    (List.replicate index .one ++ .zero :: tail selector old word capacity rightFrame))

theorem input_encoding (l : CNF.Literal) (selector old : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    inputTape l.positive l.index selector old word capacity leftFrame rightFrame =
      fromRight leftFrame ((CNFEncoding.literal l).map bitToSymbol ++ tail selector old word capacity rightFrame) := by
  rcases l with ⟨index, positive⟩
  cases positive <;> simp [inputTape, CNFEncoding.literal, VerifierToken.tag, PrefixCode.encodeNat, List.map_replicate, bitToSymbol]

def prepare (positive : Bool) : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, s => if s = bitToSymbol (!positive) then ⟨.running 1, s, .right⟩ else ⟨.halted .reject, s, .stay⟩
    | 1, s => if s = bitToSymbol positive then ⟨.running 2, .mark, .right⟩ else ⟨.halted .reject, s, .stay⟩
    | 2, .one => ⟨.running 2, .one, .right⟩
    | 2, .zero => ⟨.running 3, .mark, .left⟩
    | 3, .one => ⟨.running 3, .one, .left⟩
    | 3, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def restore (positive : Bool) : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .zero, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.halted .accept, bitToSymbol positive, .left⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def inputTail (positive : Bool) (index : Nat) (rest leftFrame : List Symbol) : Tape :=
  fromRight leftFrame (bitToSymbol (!positive) :: bitToSymbol positive ::
    (List.replicate index .one ++ .zero :: rest))

theorem prepare_tail (positive : Bool) (index : Nat) (rest leftFrame : List Symbol) :
    steps (prepare positive) ⟨.running (prepare positive).start, inputTail positive index rest leftFrame⟩
      (2 * index + 4) = ⟨.halted .accept,
        fromRight (bitToSymbol (!positive) :: leftFrame) (.mark :: (List.replicate index .one ++ .mark :: rest))⟩ := by
  let left := bitToSymbol (!positive) :: leftFrame
  have hstart := step_right (prepare positive) 0 (bitToSymbol (!positive)) (bitToSymbol (!positive)) (.running 1)
    leftFrame (bitToSymbol positive :: (List.replicate index .one ++ .zero :: rest)) (by cases positive <;> rfl)
  have hmark := step_right (prepare positive) 1 (bitToSymbol positive) .mark (.running 2)
    left (List.replicate index .one ++ .zero :: rest) (by cases positive <;> rfl)
  have hscan := scan_right (prepare positive) 2 id (List.replicate index .one) (.mark :: left) (.zero :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hturn := step_left (prepare positive) 2 .zero .mark (.running 3)
    (List.replicate index .one ++ .mark :: left) rest rfl
  have hback := scan_left (prepare positive) 3 id (List.replicate index .one) (.mark :: left) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hback
  have hhalt : steps (prepare positive) ⟨.running 3,
      fromLeft (.mark :: left) (List.replicate index .one ++ .mark :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight left (.mark :: (List.replicate index .one ++ .mark :: rest))⟩ := rfl
  have ht := chain (chain (chain (chain (chain (j := 1) hstart (k := 1) hmark) hscan) (k := 1) hturn) hback) hhalt
  have htime : 1 + 1 + index + 1 + index + 1 = 2 * index + 4 := by omega
  rw [htime] at ht
  exact ht

theorem restore_tail (positive : Bool) (index : Nat) (rest leftFrame : List Symbol) :
    steps (restore positive) ⟨.running (restore positive).start,
      fromRight (innerFrame index (bitToSymbol (!positive) :: leftFrame)) (.mark :: rest)⟩
      (index + 2) = ⟨.halted .accept, inputTail positive index rest leftFrame⟩ := by
  let left := bitToSymbol (!positive) :: leftFrame
  have hstart := step_left (restore positive) 0 .mark .zero (.running 1)
    (innerFrame index left) rest rfl
  have hscan := scan_left (restore positive) 1 id (List.replicate index .one) (.mark :: left) (.zero :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hput := step_fromLeft (restore positive) 1 .mark (bitToSymbol positive) (.halted .accept) left
    (List.replicate index .one ++ .zero :: rest) rfl
  have ht := chain (chain (j := 1) hstart hscan) (k := 1) hput
  have htime : 1 + index + 1 = index + 2 := by omega
  rw [htime] at ht
  exact ht

theorem prepare_run (positive : Bool) (index selector old : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps (prepare positive)
      ⟨.running (prepare positive).start, inputTape positive index selector old word capacity leftFrame rightFrame⟩
      (2 * index + 4) = ⟨.halted .accept,
        RemoteAdd.inputTape index selector old word capacity (bitToSymbol (!positive) :: leftFrame) rightFrame⟩ :=
  prepare_tail positive index (tail selector old word capacity rightFrame) leftFrame

theorem restore_run (positive : Bool) (index selector old : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps (restore positive) ⟨.running (restore positive).start,
      FramedFor.inputTape selector old word capacity (innerFrame index (bitToSymbol (!positive) :: leftFrame)) rightFrame⟩
      (index + 2) = ⟨.halted .accept, inputTape positive index selector old word capacity leftFrame rightFrame⟩ :=
  restore_tail positive index (tail selector old word capacity rightFrame) leftFrame

/-- Advance over one restored literal to the next source symbol. -/
def skip : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 1, s, .right⟩
    | 1, .zero | 1, .one => ⟨.running 2, s, .right⟩
    | 2, .one => ⟨.running 2, .one, .right⟩
    | 2, .zero => ⟨.halted .accept, .zero, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem skip_run (l : CNF.Literal) (rest left : List Symbol) :
    steps skip ⟨.running skip.start, fromRight left ((CNFEncoding.literal l).map bitToSymbol ++ rest)⟩
      (l.index + 3) = ⟨.halted .accept, fromRight (((CNFEncoding.literal l).map bitToSymbol).reverse ++ left) rest⟩ := by
  rcases l with ⟨index, positive⟩
  have hs := step_right skip 0 (bitToSymbol (!positive)) (bitToSymbol (!positive)) (.running 1) left
    (bitToSymbol positive :: (List.replicate index .one ++ .zero :: rest)) (by cases positive <;> rfl)
  have hm := step_right skip 1 (bitToSymbol positive) (bitToSymbol positive) (.running 2)
    (bitToSymbol (!positive) :: left) (List.replicate index .one ++ .zero :: rest) (by cases positive <;> rfl)
  have hw := scan_right skip 2 id (List.replicate index .one)
    (bitToSymbol positive :: bitToSymbol (!positive) :: left) (.zero :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hw
  have hh := step_right skip 2 .zero .zero (.halted .accept)
    (List.replicate index .one ++ bitToSymbol positive :: bitToSymbol (!positive) :: left) rest rfl
  have ht := chain (chain (chain (j := 1) hs (k := 1) hm) hw) (k := 1) hh
  have he : 1 + 1 + index + 1 = index + 3 := by omega
  rw [he] at ht
  cases positive <;> simpa [CNFEncoding.literal, VerifierToken.tag, PrefixCode.encodeNat,
    bitToSymbol, List.map_replicate, List.reverse_append, List.reverse_replicate, List.append_assoc] using ht

theorem input_blank_tail (positive : Bool) (index selector old : Nat) (word : BitString)
    (capacity : Nat) (leftFrame : List Symbol) :
    TapeEquiv (inputTape positive index selector old word capacity leftFrame [])
      (inputTape positive index selector old word 0 leftFrame []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (bitToSymbol positive ::
    (List.replicate index .one ++ .zero :: (List.replicate selector .one ++ .mark ::
      (List.replicate old .one ++ .mark :: word.map bitToSymbol)))) capacity
  simpa [inputTape, tail, RemoteAdd.suffix, fromRight, List.append_assoc] using ht

end PNP.Intuitionistic.SATArithmetic.SourceLiteral
