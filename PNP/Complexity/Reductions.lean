import PNP.Complexity.ClassP
import PNP.Complexity.ClassNP

/-!
# Polynomial-Time Reductions and NP-Completeness

A *polynomial-time many-one reduction* `L₁ ≤ₚ L₂` is a polynomial-time
computable function `f` with `x ∈ L₁ ↔ f(x) ∈ L₂`. A language is
*NP-hard* if every NP language reduces to it; *NP-complete* if it is
both NP-hard and itself in NP.

## On the definition of `polyTimeComputable`

The textbook definition is: `f` is computed by a polynomial-time TM.
The textbook theorem is: such an `f` preserves polynomial-time
decidability under precomposition — i.e., `L ∈ P` implies
`{ s | L (f s) } ∈ P`. The later `CleanReductions` module proves this
implication for actual polynomial-time transducers whose output tape is
equivalent to fresh input, using the sequential-composition combinator.

Here we invert the relationship and *define* `polyTimeComputable` by
its essential downstream consequence: closure of P under precomposition.
This keeps the historical interface and its downstream theorems independent
of TM combinator machinery. Actual machine computation is separately recorded
by `TM.PolyTimeFunction` and the stronger `TM.CleanPolyTimeFunction`; no
converse from this closure property to machine computation is used.

This is the only place in this file we depart from a constructive
TM-based formulation. The downstream P/NP theorems — `reduces_refl`,
`reduces_trans`, `reduces_in_p`, `npc_in_p_implies_p_eq_np` — all go
through cleanly.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

-- ============================================================================
-- Section 1: Polynomial-Time Computable Functions
-- ============================================================================

/-- A function on bitstrings is *polynomial-time computable* — defined
    here by its closure property: precomposing it with any language
    in P yields another language in P.

    `cleanPolyTimeFunction_polyTimeComputable` in `CleanReductions` proves
    this property from a fresh-tape polynomial-time transducer. -/
def polyTimeComputable (f : BitString → BitString) : Prop :=
  ∀ L : Language, inP L → inP (fun s => L (f s))

/-- The identity function is polynomial-time computable. -/
theorem polyTimeComputable_id : polyTimeComputable id := by
  intro L hL
  -- `fun s => L (id s)` is definitionally `L`
  exact hL

/-- Polynomial-time computable functions compose. -/
theorem polyTimeComputable_comp {f g : BitString → BitString}
    (hf : polyTimeComputable f) (hg : polyTimeComputable g) :
    polyTimeComputable (g ∘ f) := by
  intro L hL
  -- Apply g's closure to L, then f's closure to the result.
  exact hf (fun s => L (g s)) (hg L hL)

-- ============================================================================
-- Section 2: Polynomial-Time Reductions
-- ============================================================================

/-- `L₁ ≤ₚ L₂`: there's a poly-time computable `f` with `L₁ x ↔ L₂ (f x)`. -/
def polyReduces (L₁ L₂ : Language) : Prop :=
  ∃ f : BitString → BitString,
    polyTimeComputable f ∧ ∀ s, L₁ s ↔ L₂ (f s)

@[inherit_doc] scoped infix:50 " ≤ₚ " => polyReduces

-- ============================================================================
-- Section 3: NP-Hardness and NP-Completeness
-- ============================================================================

/-- `L` is NP-hard: every NP language reduces to it. -/
def NPhard (L : Language) : Prop :=
  ∀ L' : Language, inNP L' → L' ≤ₚ L

/-- `L` is NP-complete: NP-hard and itself in NP. -/
def NPcomplete (L : Language) : Prop :=
  inNP L ∧ NPhard L

-- ============================================================================
-- Section 4: Properties of Reduction
-- ============================================================================

/-- Reduction is reflexive — the identity reduces `L` to itself. -/
theorem reduces_refl (L : Language) : L ≤ₚ L :=
  ⟨id, polyTimeComputable_id, fun _ => Iff.rfl⟩

/-- Reduction is transitive. -/
theorem reduces_trans {L₁ L₂ L₃ : Language}
    (h₁₂ : L₁ ≤ₚ L₂) (h₂₃ : L₂ ≤ₚ L₃) : L₁ ≤ₚ L₃ := by
  obtain ⟨f, hf, hL₁₂⟩ := h₁₂
  obtain ⟨g, hg, hL₂₃⟩ := h₂₃
  exact ⟨g ∘ f, polyTimeComputable_comp hf hg,
         fun s => (hL₁₂ s).trans (hL₂₃ (f s))⟩

/-- If `L₁ ≤ₚ L₂` and `L₂ ∈ P`, then `L₁ ∈ P`. Falls out directly from
    the closure property defining `polyTimeComputable`. -/
theorem reduces_in_p {L₁ L₂ : Language}
    (hred : L₁ ≤ₚ L₂) (hP : inP L₂) : inP L₁ := by
  obtain ⟨f, hf, hL₁₂⟩ := hred
  -- L₁ is pointwise equivalent to L₂ ∘ f, so they are equal as predicates.
  have heq : L₁ = fun s => L₂ (f s) := by
    funext s
    exact propext (hL₁₂ s)
  rw [heq]
  exact hf L₂ hP

-- ============================================================================
-- Section 5: The P vs NP Statement
-- ============================================================================

/-- `P = NP` (as classes): every NP language is in P. Combined with
    `p_subset_np`, this gives the full equality of classes. -/
def PeqNP : Prop := ∀ L : Language, inNP L → inP L

/-- `P ≠ NP`: some NP language is not in P. -/
def PneqNP : Prop := ¬ PeqNP

-- ============================================================================
-- Section 6: The Main Reduction Lemma
-- ============================================================================

/-- If any NP-complete language is in P, then P = NP. This is the
    classical reason NP-completeness matters: a polynomial-time
    algorithm for a single NP-complete problem would settle P vs NP. -/
theorem npc_in_p_implies_p_eq_np :
    (∃ L : Language, NPcomplete L ∧ inP L) → PeqNP := by
  intro ⟨L, ⟨_, hL_hard⟩, hL_p⟩ L' hL'_np
  exact reduces_in_p (hL_hard L' hL'_np) hL_p

end PNP.Complexity
