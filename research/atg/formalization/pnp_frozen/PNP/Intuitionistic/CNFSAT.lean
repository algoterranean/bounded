import PNP.Intuitionistic.CNFEncoding
import PNP.Intuitionistic.WordCode
import PNP.Intuitionistic.SATChecker

/-! Ordinary CNF satisfiability is preserved in both directions by an explicit
map into the frozen arithmetic SAT language. This proves the semantic and
output-length parts of a prospective reduction, not its TM running time or
SAT NP-hardness. -/
namespace PNP.Intuitionistic.SATArithmetic.CNFSAT

open PNP.Problems

def assignmentCode (m : Nat) (σ : CNF.Assignment) : Nat :=
  WordCode.code ((List.range m).map σ)

theorem assignment_length (m : Nat) (σ : CNF.Assignment) :
    bitLength (assignmentCode m σ) = m + 1 := by
  simp only [assignmentCode, WordCode.length, List.length_map, List.length_range]

theorem assignment_value (m : Nat) (σ : CNF.Assignment) (j : Nat) (hj : j < m) :
    CNFEncoding.assignment m (assignmentCode m σ) j = σ j := by
  have h := WordCode.digit ((List.range m).map σ) j (by simpa using hj)
  simpa only [CNFEncoding.assignment, assignmentCode, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range] using h

def encodeWith (m : Nat) (f : CNF.Formula) : Nat := WordCode.code (CNFEncoding.encode (CNF.normalize m f))
def encode (f : CNF.Formula) : Nat := encodeWith f.variables f

theorem verify_encode {m a : Nat} {f : CNF.Formula} (hf : f.Bounded m)
    (ha : 1 ≤ a) (hw : a < 2 ^ bitLength (encodeWith m f)) :
    verify (encodeWith m f) a =
      (decide (m ≤ AssignmentWord.payloadLength a) &&
        f.eval (CNFEncoding.assignment (AssignmentWord.payloadLength a) a)) := by
  have hx : 1 ≤ encodeWith m f := WordCode.positive _
  rw [SATChecker.verify_eq hx ha hw]
  simp only [encodeWith, WordCode.word_code, CNFEncoding.normalized_accepts_eq _ _ _ _ hf]

theorem sat_iff (m : Nat) (f : CNF.Formula) (hf : f.Bounded m) :
    SATLanguage (encodeWith m f) ↔ CNF.Satisfiable f := by
  change (sat (.var 2)).truth (fun v => if v = 2 then encodeWith m f else 0) ↔ _
  rw [sat_truth]
  change (∃ a, verify (encodeWith m f) a = true) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hapos, halen⟩ := verify_bounds ha
    have hw := Nat.lt_of_lt_of_le (lt_two_pow_bitLength a) (Nat.pow_le_pow_right (by decide) halen)
    rw [verify_encode hf hapos hw] at ha
    exact ⟨CNFEncoding.assignment (AssignmentWord.payloadLength a) a, (Bool.and_eq_true_iff.mp ha).2⟩
  · rintro ⟨σ, hσ⟩
    have hlen : bitLength (assignmentCode m σ) ≤ bitLength (encodeWith m f) := by
      rw [assignment_length, encodeWith, WordCode.length]
      have := CNFEncoding.normalized_length_lower m f
      omega
    have hw := Nat.lt_of_lt_of_le (lt_two_pow_bitLength (assignmentCode m σ))
      (Nat.pow_le_pow_right (by decide) hlen)
    refine ⟨assignmentCode m σ, ?_⟩
    have hapos : 1 ≤ assignmentCode m σ := WordCode.positive _
    rw [verify_encode hf hapos hw]
    have hp : AssignmentWord.payloadLength (assignmentCode m σ) = m := by
      simp only [AssignmentWord.payloadLength, assignment_length, Nat.add_sub_cancel]
    rw [hp]
    have he := CNF.Formula.eval_congr hf (assignment_value m σ)
    simp only [Nat.le_refl, decide_true, Bool.true_and, he, hσ]

/-- No normalization or assignment-width hypothesis remains on the input CNF. -/
theorem encode_correct (f : CNF.Formula) : SATLanguage (encode f) ↔ CNF.Satisfiable f :=
  sat_iff f.variables f f.bounded_variables

theorem encode_length_bound (f : CNF.Formula) :
    bitLength (encode f) ≤ (CNFEncoding.encode f).length * ((CNFEncoding.encode f).length + 8) + 1 := by
  rw [encode, encodeWith, WordCode.length]
  exact Nat.add_le_add_right (CNFEncoding.normalized_length_bound f) 1

end PNP.Intuitionistic.SATArithmetic.CNFSAT
