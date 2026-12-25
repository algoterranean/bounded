import PNP.Complexity.TableauBounds
import PNP.Complexity.UniversalBoundedCertificates
import PNP.Intuitionistic.LocalConstraintSAT

/-! An explicit map from universal bounded NTM acceptance to the unchanged
SAT language. Correctness holds on every raw source word, with malformed
instances sent to a fixed unsatisfiable formula. Output length has a uniform
degree-eight polynomial bound. A polynomial-time machine implementing this
specific map is still required before claiming a complexity reduction. -/
namespace PNP.Intuitionistic.SATArithmetic.BoundedSAT

open PNP.Strings PNP.TM PNP.Problems PNP.Complexity
open LocalConstraints

abbrev variableBound (n : Nat) (input : BitString) (clock : Nat) : Nat :=
  TableauHistory.variables n (WindowHistory.width input clock) clock

def system (M : EffNTM n) (input : BitString) (clock : Nat) : System :=
  TableauHistory.constraints M (WindowHistory.width input clock) clock (WindowHistory.initial M input clock)

def word (M : EffNTM n) (input : BitString) (clock : Nat) : BitString :=
  LocalConstraintSAT.word (variableBound n input clock) (system M input clock)

def code (M : EffNTM n) (input : BitString) (clock : Nat) : Nat := WordCode.code (word M input clock)

theorem system_bounded (M : EffNTM n) (input : BitString) (clock : Nat) :
    (system M input clock).Bounded (variableBound n input clock) :=
  TableauHistory.constraints_bounded M _ clock _

theorem word_correct (M : EffNTM n) (input : BitString) (clock : Nat) :
    MachineComplexity.language (word M input clock) ↔ M.acceptsWithin input clock = true :=
  (LocalConstraintSAT.word_correct _ _ (system_bounded M input clock)).trans
    (TableauHistory.acceptsWithin_iff M input clock)

theorem code_correct (M : EffNTM n) (input : BitString) (clock : Nat) :
    SATLanguage (code M input clock) ↔ M.acceptsWithin input clock = true := word_correct M input clock

theorem system_size (M : EffNTM n) (input : BitString) (clock : Nat) :
    LocalConstraintSAT.size (variableBound n input clock) (system M input clock) ≤
      TableauHistory.sizeBound M (WindowHistory.width input clock) clock := by
  have ha := TableauHistory.constraints_alternatives M (WindowHistory.width input clock) clock (WindowHistory.initial M input clock)
  have hw := TableauHistory.constraints_weight M (WindowHistory.width input clock) clock (WindowHistory.initial M input clock)
  have hc := TableauHistory.constraints_length M (WindowHistory.width input clock) clock (WindowHistory.initial M input clock)
  simp only [LocalConstraintSAT.size, system, variableBound, TableauHistory.sizeBound]
  omega

/-- The source-system quartic is p(N)=161+590*N+601*N^2+285*N^3+56*N^4.
The full frozen output bound is 2+27*p(N)+10*p(N)^2. -/
def outputPolynomial : Polynomial := Polynomial.compose [2, 27, 10] TableauHistory.sizePolynomial

theorem quadratic_eval (N : Nat) : Polynomial.eval [2, 27, 10] N = 10 * N * N + 27 * N + 2 := by
  simp only [Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_comm]
  omega

theorem outputPolynomial_eval (N : Nat) :
    outputPolynomial.eval N = 10 * TableauHistory.sizePolynomial.eval N * TableauHistory.sizePolynomial.eval N +
      27 * TableauHistory.sizePolynomial.eval N + 2 := by
  rw [outputPolynomial, Polynomial.eval_compose, quadratic_eval]

theorem word_length (M : EffNTM n) (input : BitString) (clock N : Nat)
    (hn : n ≤ N) (hf : M.fanout ≤ N) (hw : WindowHistory.width input clock ≤ 2 * N + 4) (ht : clock ≤ N) :
    (word M input clock).length ≤ outputPolynomial.eval N := by
  rw [outputPolynomial, Polynomial.eval_compose]
  have hs := Nat.le_trans (system_size M input clock)
    (TableauHistory.sizeBound_polynomial M _ clock N hn hf hw ht)
  have ho := LocalConstraintSAT.word_length_quadratic _ _ (system_bounded M input clock)
  rw [← quadratic_eval (LocalConstraintSAT.size (variableBound n input clock) (system M input clock))] at ho
  exact Nat.le_trans ho (Polynomial.eval_mono [2, 27, 10] hs)

theorem states_le_description (M : EffNTM n) : n ≤ (UniversalBoundedNP.encodeMachine ⟨n, M⟩).length := by
  simp only [UniversalBoundedNP.encodeMachine, List.length_append, PrefixCode.encodeNat_length]
  omega

theorem fanout_le_description (M : EffNTM n) : M.fanout ≤ (UniversalBoundedNP.encodeMachine ⟨n, M⟩).length := by
  have hmax : ∀ xs : List Nat, (∀ x ∈ xs, x ≤ (UniversalBoundedNP.encodeMachine ⟨n, M⟩).length) →
      xs.foldr max 0 ≤ (UniversalBoundedNP.encodeMachine ⟨n, M⟩).length := by
    intro xs hx
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
        simp only [List.foldr_cons, Nat.max_le]
        exact ⟨hx x (by simp), ih (fun y hy => hx y (by simp [hy]))⟩
  apply hmax
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨q, _, s, _, rfl⟩ := hx
  exact UniversalBoundedNP.choices_length_le_description M q s

theorem parsed_bounds {encoded input : BitString} {M : EffNTM n} {clock : Nat}
    (hp : UniversalBoundedNP.instanceCode.parse encoded = some ((⟨n, M⟩, input, clock), [])) :
    n ≤ encoded.length ∧ M.fanout ≤ encoded.length ∧
      WindowHistory.width input clock ≤ 2 * encoded.length + 4 ∧ clock ≤ encoded.length := by
  have hsize := UniversalBoundedNP.instanceCode.parsed_length hp
  rw [UniversalBoundedNP.instance_encode_length] at hsize
  simp only [List.length_nil] at hsize
  have hn := states_le_description M
  have hf := fanout_le_description M
  simp only [WindowHistory.width]
  omega

/-- Raw empty-clause CNF, with no variables: a fixed unsatisfiable output. -/
def rejectWord : BitString := [false, false, true, true]

theorem rejectWord_not_language : ¬ MachineComplexity.language rejectWord := by
  change ¬ SATLanguage (CNFSAT.encode [[]])
  rw [CNFSAT.encode_correct]
  rintro ⟨σ, h⟩
  simp [CNF.Formula.eval, CNF.Clause.eval] at h

/-- Total explicit source-word map. Invalid descriptions, invalid bounds and
unconsumed suffixes all map to the same unsatisfiable target word. -/
def reduce (input : BitString) : BitString :=
  match UniversalBoundedNP.instanceCode.parse input with
  | some ((⟨_, M⟩, bits, clock), []) => word M bits clock
  | _ => rejectWord

theorem reduce_encode (M : EffNTM n) (input : BitString) (clock : Nat) :
    reduce (UniversalBoundedNP.instanceCode.encode (⟨n, M⟩, input, clock)) = word M input clock := by
  have h := UniversalBoundedNP.instanceCode.roundtrip (⟨n, M⟩, input, clock) []
  simp only [List.append_nil] at h
  simp only [reduce, h]

/-- Semantic correctness on all raw inputs, including malformed encodings.
This theorem alone is not a polynomial-time reduction claim. -/
theorem reduce_correct (input : BitString) :
    MachineComplexity.language (reduce input) ↔ UniversalBoundedNP.language input := by
  unfold reduce
  split
  next n M bits clock hp =>
    simpa only [UniversalBoundedNP.language, UniversalBoundedNP.decide, hp] using word_correct M bits clock
  next hp =>
    simp only [rejectWord_not_language, UniversalBoundedNP.language, UniversalBoundedNP.decide]
    simp

/-- A single polynomial in the actual raw source word length, independent
of the encoded machine, input and unary clock. -/
theorem reduce_length (input : BitString) : (reduce input).length ≤ outputPolynomial.eval input.length := by
  unfold reduce
  split
  next n M bits clock hp =>
    obtain ⟨hn, hf, hw, ht⟩ := parsed_bounds hp
    exact word_length M bits clock input.length hn hf hw ht
  next =>
    have h := Polynomial.eval_mono outputPolynomial (Nat.zero_le input.length)
    have hz : outputPolynomial.eval 0 = 263559 := by decide
    rw [hz] at h
    exact Nat.le_trans (by decide : rejectWord.length ≤ 263559) h

end PNP.Intuitionistic.SATArithmetic.BoundedSAT
