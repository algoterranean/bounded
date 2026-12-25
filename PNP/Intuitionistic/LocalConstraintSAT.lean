import PNP.Problems.LocalConstraints
import PNP.Intuitionistic.CNFSAT
import PNP.Intuitionistic.MachineComplexity

/-! Local constraint systems mapped to the unchanged arithmetic SAT language.
The source is explicit finite data, with fresh selector names computed from
its alternative counts. Correctness and a quadratic output-size bound are
proved here. No polynomial transducer runtime or NP-hardness is asserted. -/
namespace PNP.Intuitionistic.SATArithmetic.LocalConstraintSAT

open PNP.Problems
open LocalConstraints

def variables (base : Nat) (s : System) : Nat := base + alternatives s

def word (base : Nat) (s : System) : PNP.Strings.BitString :=
  CNFEncoding.encode (CNF.normalize (variables base s) (compile base s))

def code (base : Nat) (s : System) : Nat := WordCode.code (word base s)

theorem code_correct (base : Nat) (s : System) (hs : s.Bounded base) :
    SATLanguage (code base s) ↔ ∃ σ, s.eval σ = true := by
  change SATLanguage (CNFSAT.encodeWith (variables base s) (compile base s)) ↔ _
  exact (CNFSAT.sat_iff _ _ (compile_bounded base s hs)).trans
    (compile_satisfiable_iff base s hs)

theorem word_correct (base : Nat) (s : System) (hs : s.Bounded base) :
    MachineComplexity.language (word base s) ↔ ∃ σ, s.eval σ = true :=
  code_correct base s hs

theorem literals_length_bound (m : Nat) (c : CNF.Clause) (hc : c.Bounded m) :
    (CNFEncoding.literals c).length ≤ (m + 3) * c.length := by
  induction c with
  | nil => simp [CNFEncoding.literals]
  | cons l c ih =>
      have hl := hc l (by simp)
      have hr := ih (fun l hl => hc l (by simp [hl]))
      simp only [CNFEncoding.literals, List.length_append, CNFEncoding.literal_length,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem clauses_length_bound (m : Nat) (f : CNF.Formula) (hf : f.Bounded m) :
    (CNFEncoding.clauses f).length ≤ (m + 3) * occurrences f + 2 * f.length := by
  induction f with
  | nil => simp [CNFEncoding.clauses, occurrences]
  | cons c f ih =>
      have hc := literals_length_bound m c (hf c (by simp))
      have hr := ih (fun c hc => hf c (by simp [hc]))
      simp only [CNFEncoding.clauses, List.length_append, List.length_cons,
        List.length_nil, occurrences, Nat.mul_add, Nat.mul_one]
      omega

theorem formula_length_bound (m : Nat) (f : CNF.Formula) (hf : f.Bounded m) :
    (CNFEncoding.encode f).length ≤ (m + 3) * occurrences f + 2 * f.length + 2 := by
  have h := clauses_length_bound m f hf
  simp only [CNFEncoding.encode, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Includes the unary variable names, all selector guards and all clauses
that normalize first-occurrence order for the frozen parser. -/
theorem word_length_bound (base : Nat) (s : System) (hs : s.Bounded base) :
    (word base s).length ≤
      variables base s * (variables base s + 7) +
      (variables base s + 3) * (alternatives s + 2 * systemWeight s) +
      2 * (s.length + systemWeight s) + 2 := by
  have h := formula_length_bound (variables base s) (compile base s) (compile_bounded base s hs)
  simp only [compile_occurrences, compile_length] at h
  rw [word, CNFEncoding.normalized_length]
  omega

/-- A structural source-size measure. Establishing an input serialization and
an actual machine runtime is intentionally a separate construction. -/
def size (base : Nat) (s : System) : Nat :=
  base + alternatives s + systemWeight s + s.length

theorem word_length_quadratic (base : Nat) (s : System) (hs : s.Bounded base) :
    (word base s).length ≤ 10 * size base s * size base s + 27 * size base s + 2 := by
  have h := word_length_bound base s hs
  have hv : variables base s ≤ 2 * size base s := by simp only [variables, size]; omega
  have ha : alternatives s + 2 * systemWeight s ≤ 3 * size base s := by
    simp only [size]; omega
  have hc : s.length + systemWeight s ≤ 2 * size base s := by
    simp only [size]; omega
  have h1 := Nat.mul_le_mul hv (Nat.add_le_add_right hv 7)
  have h2 := Nat.mul_le_mul (Nat.add_le_add_right hv 3) ha
  have h3 := Nat.mul_le_mul_left 2 hc
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h h1 h2 h3 ⊢
  omega

theorem code_length_quadratic (base : Nat) (s : System) (hs : s.Bounded base) :
    bitLength (code base s) ≤ 10 * size base s * size base s + 27 * size base s + 3 := by
  rw [code, WordCode.length]
  have h := word_length_quadratic base s hs
  omega

end PNP.Intuitionistic.SATArithmetic.LocalConstraintSAT
