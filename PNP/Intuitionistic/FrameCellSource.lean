import PNP.Intuitionistic.FrameConstraintStep

/-! All four unchanged-symbol constraints for one tape cell. Four calls are a
fixed alphabet constant. Numeric indices remain tape data and advance by four;
the unchanged head index is retained for the outer cell loop. -/
namespace PNP.Intuitionistic.SATArithmetic.FrameCellSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def lastTwo : TM 546 := seq FrameConstraintStep.machine FrameConstraintStep.machine
def lastThree : TM 819 := seq FrameConstraintStep.machine lastTwo
def machine : TM 1092 := seq FrameConstraintStep.machine lastThree

def bits (head before after : Nat) : BitString :=
  FrameConstraintSource.bits head before after ++ FrameConstraintSource.bits head (before+1) (after+1) ++
  FrameConstraintSource.bits head (before+2) (after+2) ++ FrameConstraintSource.bits head (before+3) (after+3)
def space (head before after : Nat) : Nat :=
  FrameConstraintStep.space head before after + FrameConstraintStep.space head (before+1) (after+1) +
  FrameConstraintStep.space head (before+2) (after+2) + FrameConstraintStep.space head (before+3) (after+3)

theorem source_eq (head before after : Nat) (rest : LocalConstraints.System) :
    bits head before after ++ SystemWriter.source rest =
      SystemWriter.source ((TableauStep.symbols.map fun s => TableauStep.frame head
        (before+Encoding.encodeSymbol s) (after+Encoding.encodeSymbol s)) ++ rest) := by
  simp only [bits, List.append_assoc]
  rw [FrameConstraintSource.source_eq, FrameConstraintSource.source_eq,
    FrameConstraintSource.source_eq, FrameConstraintSource.source_eq]
  rfl

theorem bits_length (head before after : Nat) : (bits head before after).length = 4*head+8*before+8*after+120 := by
  simp only [bits, List.length_append, FrameConstraintSource.bits_length]
  omega

theorem space_eq (head before after : Nat) : space head before after = (bits head before after).length+8 := by
  simp only [space, bits, List.length_append, FrameConstraintStep.space]
  omega

def measure (head before after written : Nat) : Nat := head+before+after+written+(bits head before after).length+8
def runtime (head before after written : Nat) : Nat := 4 * FrameConstraintStep.polynomial.eval (measure head before after written)

theorem run (head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape head before after word (space head before after+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape head (before+4) (after+4) (word ++ bits head before after) (spare+1) left right⟩ := by
  let b0 := FrameConstraintSource.bits head before after
  let b1 := FrameConstraintSource.bits head (before+1) (after+1)
  let b2 := FrameConstraintSource.bits head (before+2) (after+2)
  let b3 := FrameConstraintSource.bits head (before+3) (after+3)
  let s1 := FrameConstraintStep.space head (before+1) (after+1)
  let s2 := FrameConstraintStep.space head (before+2) (after+2)
  let s3 := FrameConstraintStep.space head (before+3) (after+3)
  let w1 := word ++ b0
  let w2 := w1 ++ b1
  let w3 := w2 ++ b2
  obtain ⟨a, ha, ht⟩ := FrameConstraintStep.run head (before+3) (after+3) w3 spare left right
  obtain ⟨b, hb, hu⟩ := FrameConstraintStep.run head (before+2) (after+2) w2 (s3+spare) left right
  simp only [Nat.add_assoc, Nat.reduceAdd] at hu
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs FrameConstraintStep.machine FrameConstraintStep.machine _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := FrameConstraintStep.run head (before+1) (after+1) w1 (s2+(s3+spare)) left right
  simp only [Nat.add_assoc, Nat.reduceAdd] at hw
  obtain ⟨e, he, hx⟩ := seq_bounded_runs FrameConstraintStep.machine lastTwo _ _ _ d c .accept hw hv
  obtain ⟨f, hf, hy⟩ := FrameConstraintStep.run head before after word (s1+(s2+(s3+spare))) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs FrameConstraintStep.machine lastThree _ _ _ f e .accept hy hx
  refine ⟨k, ?_, ?_⟩
  · let N := measure head before after word.length
    have h0 := FrameConstraintStep.runtime_le head before after word.length N (by simp only [N, measure]; omega)
    have h1 := FrameConstraintStep.runtime_le head (before+1) (after+1) w1.length N (by
      simp only [N, measure, bits, w1, b0, List.length_append, FrameConstraintSource.bits_length]; omega)
    have h2 := FrameConstraintStep.runtime_le head (before+2) (after+2) w2.length N (by
      simp only [N, measure, bits, w2, w1, b0, b1, List.length_append, FrameConstraintSource.bits_length]; omega)
    have h3 := FrameConstraintStep.runtime_le head (before+3) (after+3) w3.length N (by
      simp only [N, measure, bits, w3, w2, w1, b0, b1, b2, List.length_append, FrameConstraintSource.bits_length]; omega)
    change k ≤ 4*FrameConstraintStep.polynomial.eval N
    omega
  · have hcap : FrameConstraintStep.space head before after+(s1+(s2+(s3+spare)))+1 = space head before after+spare+1 := by
      simp only [space, s1, s2, s3]; omega
    simpa only [hcap, w3, w2, w1, b0, b1, b2, b3, bits, List.append_assoc, Nat.add_assoc, Nat.reduceAdd] using hr

def dimensionPolynomial : Polynomial := [128,9]
def polynomial : Polynomial := Polynomial.compose (Polynomial.scalarMul 4 FrameConstraintStep.polynomial) dimensionPolynomial

theorem runtime_le (head before after written n : Nat) (h : head+before+after+written ≤ n) :
    runtime head before after written ≤ polynomial.eval n := by
  have hm : measure head before after written ≤ dimensionPolynomial.eval n := by
    simp only [measure, bits_length, dimensionPolynomial, Polynomial.eval]; omega
  have hp := Polynomial.eval_mono FrameConstraintStep.polynomial hm
  rw [polynomial, Polynomial.eval_compose, Polynomial.eval_scalarMul]
  exact Nat.mul_le_mul_left 4 hp

theorem run_blank_tail (head before after : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape head before after word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape head (before+4) (after+4) (word ++ bits head before after) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run head before after word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space head before after+0+1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.FrameCellSource
