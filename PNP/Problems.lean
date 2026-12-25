import PNP.Strings

/-!
# Decision Problems as Languages

A *decision problem* asks, for each input, a yes/no question. We model
this as a *language* — a predicate on `BitString` that selects the
"yes" inputs.

## Key Insights
- `Language` is just `BitString → Prop`.
- Set operations on languages correspond to logical connectives on predicates.
- `compl` (complement) and De Morgan's laws bridge `¬`/`∧`/`∨` and classical logic.
- Some equalities (`compl_compl`, `de_morgan_2` forward direction) require
  classical reasoning — they're not constructively provable.
-/

namespace PNP.Problems

open PNP.Strings

-- ============================================================================
-- Section 1: Languages as Predicates
-- ============================================================================

/-- A *language* is a predicate on `BitString` — equivalently,
    the characteristic function of a set of "yes" inputs. -/
def Language := BitString → Prop

/-- Membership in a language is just predicate application. -/
def mem (s : BitString) (L : Language) : Prop := L s

-- ============================================================================
-- Section 2: Set Operations
--
-- Union, intersection, complement on languages correspond to ∨, ∧, ¬ on
-- their underlying predicates.
-- ============================================================================

/-- Union: `s ∈ L₁ ∪ L₂ ↔ s ∈ L₁ ∨ s ∈ L₂`. -/
def union (L₁ L₂ : Language) : Language := fun s => L₁ s ∨ L₂ s

/-- Intersection: `s ∈ L₁ ∩ L₂ ↔ s ∈ L₁ ∧ s ∈ L₂`. -/
def inter (L₁ L₂ : Language) : Language := fun s => L₁ s ∧ L₂ s

/-- Complement: `s ∈ L^c ↔ s ∉ L`. -/
def compl (L : Language) : Language := fun s => ¬ L s

-- ============================================================================
-- Section 3: Example Languages
-- ============================================================================

/-- The empty language — rejects every string. -/
def emptyLang : Language := fun _ => False

/-- The universal language — accepts every string. -/
def universalLang : Language := fun _ => True

/-- Strings of even length. -/
def evenLength : Language := fun s => s.length % 2 = 0

-- ============================================================================
-- Section 4: Algebraic Properties
--
-- Equality of languages reduces (via `funext`) to pointwise equality of
-- propositions, which reduces (via `propext`) to logical equivalence.
-- ============================================================================

/-- Union is commutative. -/
theorem union_comm (L₁ L₂ : Language) : union L₁ L₂ = union L₂ L₁ := by
  funext s
  apply propext
  exact ⟨Or.symm, Or.symm⟩

/-- Intersection is commutative. -/
theorem inter_comm (L₁ L₂ : Language) : inter L₁ L₂ = inter L₂ L₁ := by
  funext s
  apply propext
  exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩

/-- Double complement is the identity — REQUIRES CLASSICAL LOGIC.
    The forward direction `¬¬P → P` is double-negation elimination. -/
theorem compl_compl (L : Language) : compl (compl L) = L := by
  funext s
  apply propext
  constructor
  · intro hnn
    -- hnn : ¬¬(L s); use classical reasoning to extract L s
    cases Classical.em (L s) with
    | inl h  => exact h
    | inr hn => exact absurd hn hnn
  · intro h hn
    exact hn h

/-- De Morgan I: complement of union is intersection of complements.
    Constructively provable — no classical axiom needed. -/
theorem de_morgan_1 (L₁ L₂ : Language) :
    compl (union L₁ L₂) = inter (compl L₁) (compl L₂) := by
  funext s
  apply propext
  constructor
  · intro h
    exact ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩
  · intro ⟨hna, hnb⟩ h
    cases h with
    | inl ha => exact hna ha
    | inr hb => exact hnb hb

/-- De Morgan II: complement of intersection is union of complements.
    The forward direction `¬(A ∧ B) → ¬A ∨ ¬B` requires classical logic. -/
theorem de_morgan_2 (L₁ L₂ : Language) :
    compl (inter L₁ L₂) = union (compl L₁) (compl L₂) := by
  funext s
  apply propext
  constructor
  · intro h
    -- classical: split on whether L₁ s holds
    cases Classical.em (L₁ s) with
    | inl h₁ => exact Or.inr (fun h₂ => h ⟨h₁, h₂⟩)
    | inr hn => exact Or.inl hn
  · intro h ⟨h₁, h₂⟩
    cases h with
    | inl hn => exact hn h₁
    | inr hn => exact hn h₂

end PNP.Problems
