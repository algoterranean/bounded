import PNP.Problems.CNF
import PNP.Intuitionistic.ParserSemantics

/-! Encode ordinary CNFs using the frozen parser's tags and unary indices.
Tautological clauses supply first-occurrence normalization. This file proves
semantic preservation; it does not assert a polynomial-time machine reduction. -/
namespace PNP.Intuitionistic.SATArithmetic.CNFEncoding

open PNP.Strings PNP.Problems

def literal (l : CNF.Literal) : BitString :=
  VerifierToken.tag l.positive ++ PrefixCode.encodeNat l.index

def literals : CNF.Clause → BitString
  | [] => []
  | l :: rest => literal l ++ literals rest

def clauses : CNF.Formula → BitString
  | [] => []
  | c :: rest => literals c ++ [false, false] ++ clauses rest

def encode (f : CNF.Formula) : BitString := clauses f ++ [true, true]

def assignment (m a : Nat) : CNF.Assignment := fun j => a / 2 ^ (m - j - 1) % 2 == 1

theorem literal_value (m a : Nat) (l : CNF.Literal) :
    decide (LiteralTrue (if l.positive then 3 else 4) a m l.index) = l.eval (assignment m a) := by
  have hb : a / 2 ^ (m - l.index - 1) % 2 = 0 ∨
      a / 2 ^ (m - l.index - 1) % 2 = 1 := by omega
  rcases l with ⟨j, p⟩
  cases p <;> rcases hb with hb | hb <;> simp [LiteralTrue, CNF.Literal.eval, assignment, hb]

theorem next_flag (m a : Nat) (c : Bool) (l : CNF.Literal) :
    ParserSemantics.nextClauseFlag l.positive c m a l.index = (c || l.eval (assignment m a)) := by
  simp only [ParserSemantics.nextClauseFlag, literal_value]

theorem clauses_append (f g : CNF.Formula) : clauses (f ++ g) = clauses f ++ clauses g := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [clauses, ih, List.append_assoc]

theorem literal_accepts (m a seen : Nat) (l : CNF.Literal)
    (clause all openClause : Bool) (rest : BitString) :
    ParserSemantics.accepts m a seen clause all openClause (literal l ++ rest) =
      if l.index ≤ seen ∧ l.index < m then
        ParserSemantics.accepts m a (nextSeen l.index seen)
          (ParserSemantics.nextClauseFlag l.positive clause m a l.index) all true rest
      else false := ParserSemantics.literal l.positive m a l.index seen clause all openClause rest

theorem clause_accepts (m a seen : Nat) (c : CNF.Clause) (hc : c.Bounded seen)
    (hs : seen ≤ m) (clause all openClause : Bool) (rest : BitString) :
    ParserSemantics.accepts m a seen clause all openClause (literals c ++ [false, false] ++ rest) =
      ParserSemantics.accepts m a seen false (all && (clause || c.eval (assignment m a))) false rest := by
  induction c generalizing clause openClause with
  | nil => simpa [literals, CNF.Clause.eval] using ParserSemantics.endClause m a seen clause all openClause rest
  | cons l c ih =>
      have hl := hc l (by simp)
      have hr : CNF.Clause.Bounded seen c := fun l hl => hc l (by simp [hl])
      simp only [literals, List.append_assoc]
      rw [literal_accepts]
      simp only [show l.index ≤ seen ∧ l.index < m by omega, and_self, ↓reduceIte,
        nextSeen, show l.index ≠ seen by omega, ↓reduceIte, next_flag]
      rw [← List.append_assoc, ih hr]
      simp only [CNF.Clause.eval, Bool.or_assoc]

theorem formula_accepts (m a seen : Nat) (f : CNF.Formula) (hf : f.Bounded seen)
    (hs : seen ≤ m) (all : Bool) :
    ParserSemantics.accepts m a seen false all false (encode f) =
      (all && f.eval (assignment m a)) := by
  induction f generalizing all with
  | nil => simp [encode, clauses, ParserSemantics.finish, CNF.Formula.eval]
  | cons c f ih =>
      have hc := hf c (by simp)
      have hr : CNF.Formula.Bounded seen f := fun c hc => hf c (by simp [hc])
      change ParserSemantics.accepts m a seen false all false
        ((literals c ++ [false, false] ++ clauses f) ++ [true, true]) = _
      rw [List.append_assoc, clause_accepts m a seen c hc hs, ← encode, ih hr]
      simp only [CNF.Formula.eval, Bool.false_or, Bool.and_assoc]

theorem introduction_accepts (m a j : Nat) (hj : j < m) (all : Bool) (rest : BitString) :
    ParserSemantics.accepts m a j false all false (literals (CNF.tautology j) ++ [false, false] ++ rest) =
      ParserSemantics.accepts m a (j + 1) false all false rest := by
  simp only [CNF.tautology, literals, List.append_nil, List.append_assoc]
  rw [literal_accepts]
  simp only [Nat.le_refl, hj, and_self, ↓reduceIte, nextSeen]
  rw [literal_accepts]
  simp only [show j ≤ j + 1 ∧ j < m by omega, and_self, ↓reduceIte, nextSeen,
    show j ≠ j + 1 by omega, ↓reduceIte]
  simp only [List.cons_append, List.nil_append]
  rw [ParserSemantics.endClause]
  rw [next_flag m a false ⟨j, true⟩, next_flag m a _ ⟨j, false⟩]
  cases h : assignment m a j <;> simp [CNF.Literal.eval, h]

theorem introductions_accepts (m a start count : Nat) (h : start + count ≤ m)
    (all : Bool) (rest : BitString) :
    ParserSemantics.accepts m a start false all false (clauses (CNF.introductions start count) ++ rest) =
      ParserSemantics.accepts m a (start + count) false all false rest := by
  induction count generalizing start with
  | zero => simp [CNF.introductions, clauses]
  | succ count ih =>
      simp only [CNF.introductions, clauses, List.append_assoc]
      rw [← List.append_assoc (literals _) [false, false], introduction_accepts m a start (by omega), ih (start + 1) (by omega)]
      congr 1 <;> omega

theorem normalized_accepts (m a variables : Nat) (f : CNF.Formula)
    (hf : f.Bounded variables) (hm : variables ≤ m) :
    ParserSemantics.accepts m a 0 false true false (encode (CNF.normalize variables f)) =
      f.eval (assignment m a) := by
  simp only [encode, CNF.normalize, clauses_append, List.append_assoc]
  rw [introductions_accepts m a 0 variables (by omega), Nat.zero_add]
  exact (formula_accepts m a variables f hf hm true).trans (Bool.true_and _)

theorem introductions_short (m a start count : Nat) (hs : start ≤ m) (h : m < start + count)
    (all : Bool) (rest : BitString) :
    ParserSemantics.accepts m a start false all false
      (clauses (CNF.introductions start count) ++ rest) = false := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
      simp only [CNF.introductions, clauses, List.append_assoc]
      by_cases hj : start < m
      · rw [← List.append_assoc (literals _) [false, false], introduction_accepts m a start hj]
        exact ih (start + 1) (by omega) (by omega)
      · simp only [CNF.tautology, literals, List.append_nil, List.append_assoc]
        rw [literal_accepts]
        simp only [show ¬ (start ≤ start ∧ start < m) by omega, ↓reduceIte]

theorem normalized_accepts_eq (m a variables : Nat) (f : CNF.Formula) (hf : f.Bounded variables) :
    ParserSemantics.accepts m a 0 false true false (encode (CNF.normalize variables f)) =
      (decide (variables ≤ m) && f.eval (assignment m a)) := by
  by_cases hm : variables ≤ m
  · simp only [hm, decide_true, Bool.true_and, normalized_accepts m a variables f hf hm]
  · simp only [hm, decide_false, Bool.false_and, encode, CNF.normalize, clauses_append, List.append_assoc]
    exact introductions_short m a 0 variables (by omega) (by omega) true _

theorem literal_length (l : CNF.Literal) : (literal l).length = l.index + 3 := by
  cases l with
  | mk j p => cases p <;> simp [literal, VerifierToken.tag]

theorem introductions_length (start count : Nat) :
    (clauses (CNF.introductions start count)).length = count * (2 * start + count + 7) := by
  induction count generalizing start with
  | zero => simp [CNF.introductions, clauses]
  | succ count ih =>
      simp only [CNF.introductions, clauses, CNF.tautology, literals, List.length_append,
        List.length_cons, List.length_nil, literal_length, ih]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega

theorem normalized_length (variables : Nat) (f : CNF.Formula) :
    (encode (CNF.normalize variables f)).length = variables * (variables + 7) + (encode f).length := by
  simp [encode, CNF.normalize, clauses_append, introductions_length]

theorem normalized_length_lower (variables : Nat) (f : CNF.Formula) :
    variables ≤ (encode (CNF.normalize variables f)).length := by
  rw [normalized_length]
  have h := Nat.mul_le_mul_left variables (show 1 ≤ variables + 7 by omega)
  simp only [Nat.mul_one] at h
  omega

theorem clause_variables_length (c : CNF.Clause) : c.variables ≤ (literals c).length := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons l c ih =>
      simp only [CNF.Clause.variables, literals, List.length_append, literal_length]
      omega

theorem variables_length (f : CNF.Formula) : f.variables ≤ (encode f).length := by
  have h : f.variables ≤ (clauses f).length := by
    induction f with
    | nil => exact Nat.le_refl _
    | cons c f ih =>
        have := clause_variables_length c
        simp only [CNF.Formula.variables, clauses, List.length_append, List.length_cons, List.length_nil]
        omega
  simp only [encode, List.length_append, List.length_cons, List.length_nil]
  omega

/-- A quadratic output-length bound in the ordinary unary CNF encoding's
length. A machine implementing the normalization is a separate obligation. -/
theorem normalized_length_bound (f : CNF.Formula) :
    (encode (CNF.normalize f.variables f)).length ≤ (encode f).length * ((encode f).length + 8) := by
  rw [normalized_length]
  have h := variables_length f
  have hp := Nat.mul_le_mul h (Nat.add_le_add_right h 7)
  simp only [Nat.mul_succ] at hp ⊢
  omega

end PNP.Intuitionistic.SATArithmetic.CNFEncoding
