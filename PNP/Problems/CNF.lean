import PNP.Strings

/-! Ordinary CNF syntax and semantics, independent of the arithmetic SAT
parser and of any machine encoding. Variables are natural-number names. -/
namespace PNP.Problems.CNF

structure Literal where
  index : Nat
  positive : Bool
  deriving DecidableEq, Repr

abbrev Clause := List Literal
abbrev Formula := List Clause
abbrev Assignment := Nat → Bool

def Literal.eval (σ : Assignment) (l : Literal) : Bool :=
  if l.positive then σ l.index else !σ l.index

def Clause.eval (σ : Assignment) : Clause → Bool
  | [] => false
  | l :: rest => l.eval σ || Clause.eval σ rest

def Formula.eval (σ : Assignment) : Formula → Bool
  | [] => true
  | c :: rest => c.eval σ && Formula.eval σ rest

def Satisfiable (f : Formula) : Prop := ∃ σ, f.eval σ = true

def Clause.Bounded (m : Nat) (c : Clause) : Prop := ∀ l ∈ c, l.index < m
def Formula.Bounded (m : Nat) (f : Formula) : Prop := ∀ c ∈ f, c.Bounded m

def Clause.variables : Clause → Nat
  | [] => 0
  | l :: rest => max (l.index + 1) (Clause.variables rest)

def Formula.variables : Formula → Nat
  | [] => 0
  | c :: rest => max c.variables (Formula.variables rest)

theorem Clause.bounded_variables (c : Clause) : c.Bounded c.variables := by
  induction c with
  | nil => intro l hl; cases hl
  | cons l c ih =>
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp only [Clause.variables]; omega
      · have := ih k hk
        simp only [Clause.variables]; omega

theorem Formula.bounded_variables (f : Formula) : f.Bounded f.variables := by
  induction f with
  | nil => intro c hc; cases hc
  | cons c f ih =>
      intro d hd l hl
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := Clause.bounded_variables d l hl
        simp only [Formula.variables]; omega
      · have := ih d hd l hl
        simp only [Formula.variables]; omega

def tautology (j : Nat) : Clause := [⟨j, true⟩, ⟨j, false⟩]

/-- Introduce a consecutive range of variable names in first-occurrence order. -/
def introductions (start : Nat) : Nat → Formula
  | 0 => []
  | count + 1 => tautology start :: introductions (start + 1) count

def normalize (m : Nat) (f : Formula) : Formula := introductions 0 m ++ f

theorem tautology_eval (σ : Assignment) (j : Nat) : (tautology j).eval σ = true := by
  cases h : σ j <;> simp [tautology, Clause.eval, Literal.eval, h]

theorem eval_append (σ : Assignment) (f g : Formula) :
    (f ++ g).eval σ = (f.eval σ && g.eval σ) := by
  induction f with
  | nil => simp [Formula.eval]
  | cons c f ih => simp [Formula.eval, ih, Bool.and_assoc]

theorem introductions_eval (σ : Assignment) (start count : Nat) :
    (introductions start count).eval σ = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp [introductions, Formula.eval, tautology_eval, ih]

theorem normalize_eval (σ : Assignment) (m : Nat) (f : Formula) :
    (normalize m f).eval σ = f.eval σ := by
  simp [normalize, eval_append, introductions_eval]

theorem normalize_satisfiable (m : Nat) (f : Formula) :
    Satisfiable (normalize m f) ↔ Satisfiable f := by
  simp only [Satisfiable, normalize_eval]

theorem Clause.eval_congr {σ τ : Assignment} {m : Nat} {c : Clause}
    (hc : c.Bounded m) (h : ∀ j, j < m → σ j = τ j) : c.eval σ = c.eval τ := by
  induction c with
  | nil => rfl
  | cons l c ih =>
      have hl := h l.index (hc l (by simp))
      have hr := ih (fun l hl => hc l (by simp [hl]))
      simp only [Clause.eval, Literal.eval, hl, hr]

theorem Formula.eval_congr {σ τ : Assignment} {m : Nat} {f : Formula}
    (hf : f.Bounded m) (h : ∀ j, j < m → σ j = τ j) : f.eval σ = f.eval τ := by
  induction f with
  | nil => rfl
  | cons c f ih =>
      have hc := Clause.eval_congr (hf c (by simp)) h
      have hr := ih (fun c hc => hf c (by simp [hc]))
      simp only [Formula.eval, hc, hr]

end PNP.Problems.CNF
