import PNP.Meta.PABeta

/-!
# Camp 4, Pitch 3: course-of-values recursion, internalized — the
# first structural predicate

With β reaching every finite sequence, recursively defined
predicates on codes become arithmetically definable: assert a
β-coded *construction sequence* whose every entry is locally
justified. This file builds the machinery and validates the whole
pattern on its minimal genuine instance:

- `dexBelow` / `dallBelow` — bounded quantifiers as formula
  combinators, with evaluation laws (the bounded `∀` is `¬∃¬`,
  legitimate because the semantics is classical).
- `pairT` — the pairing function as a raw *term*, with
  `pairT_evalE` (polynomial pairing pays off again).
- `beta_exists_fn` — β-existence for function segments: any
  `f : Nat → Nat` is β-matched on `[0, n]`.
- ⭐⭐ `isNumCodeD` — **"x is the code of a numeral", as an honest
  arithmetic formula**: there are β-data `(a, b, k)` whose sequence
  starts at `⌜0⌝`, steps by the successor-code equation
  `s_{i+1} = 5·s_i + 2`, and ends at `x`. `isNumCodeD_evalE` proves
  the full iff:

      `isNumCodeD.evalE ρ  ↔  ∃ n, numC n = ρ 0`

  — the first recursively-defined code predicate captured by a
  `DFormula`, in both directions. This is exactly the shape that
  `isTermCodeD`, `isFormulaCodeD`, the `substDC` graph, and
  finally the `IsProofC` graph will repeat at scale: the
  course-of-values pattern is validated end to end.

(`isNumCodeD` is not a warm-up only: the internal `exi`-clause of
the proof checker quantifies over numeral codes, so this predicate
appears verbatim in `IsProofD`.)
-/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: bounded quantifiers
-- ============================================================================

/-- Bounded existential: `∃ x < bound, A` (the bound is lifted under
    the new binder; `A` is written at the inner depth). -/
def dexBelow (bound : PATerm) (A : DFormula) : DFormula :=
  .ex (dand (dlt (.var 0) (liftT bound)) A)

/-- Bounded universal: `∀ x < bound, A`, as `¬∃x<bound.¬A`. -/
def dallBelow (bound : PATerm) (A : DFormula) : DFormula :=
  .neg (dexBelow bound (.neg A))

theorem dexBelow_evalE (bound : PATerm) (A : DFormula) (ρ : Nat → Nat) :
    (dexBelow bound A).evalE ρ ↔
      ∃ n, n < bound.evalE ρ ∧ A.evalE (pushE n ρ) := by
  show (∃ n, (dand (dlt (.var 0) (liftT bound)) A).evalE (pushE n ρ)) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    rw [dand_evalE] at hn
    obtain ⟨h1, h2⟩ := hn
    rw [dlt_evalE] at h1
    have : (PATerm.var 0).evalE (pushE n ρ) = n := rfl
    rw [this, liftT_evalE n ρ bound] at h1
    exact ⟨n, h1, h2⟩
  · rintro ⟨n, h1, h2⟩
    refine ⟨n, ?_⟩
    rw [dand_evalE]
    refine ⟨?_, h2⟩
    rw [dlt_evalE]
    show (PATerm.var 0).evalE (pushE n ρ) < (liftT bound).evalE (pushE n ρ)
    rw [liftT_evalE n ρ bound]
    exact h1

theorem dallBelow_evalE (bound : PATerm) (A : DFormula) (ρ : Nat → Nat) :
    (dallBelow bound A).evalE ρ ↔
      ∀ n, n < bound.evalE ρ → A.evalE (pushE n ρ) := by
  show (¬ (dexBelow bound (.neg A)).evalE ρ) ↔ _
  rw [dexBelow_evalE]
  constructor
  · intro h n hn
    by_cases hA : A.evalE (pushE n ρ)
    · exact hA
    · exact absurd ⟨n, hn, hA⟩ h
  · rintro h ⟨n, hn, hnA⟩
    exact hnA (h n hn)

-- ============================================================================
-- Section 2: pairing as a term
-- ============================================================================

/-- The pairing function as a raw term: `(x+y+1)·(x+y+1) + y`. -/
def pairT (x y : PATerm) : PATerm :=
  .add (.mul (.add (.add x y) (.succ .zero))
    (.add (.add x y) (.succ .zero))) y

theorem pairT_evalE (x y : PATerm) (ρ : Nat → Nat) :
    (pairT x y).evalE ρ = pair (x.evalE ρ) (y.evalE ρ) := by
  show (x.evalE ρ + y.evalE ρ + 1) *
    (x.evalE ρ + y.evalE ρ + 1) + y.evalE ρ = _
  unfold pair
  omega

-- ============================================================================
-- Section 3: β-existence for function segments
-- ============================================================================

/-- β-existence, function form: any `f : Nat → Nat` is β-matched on
    the segment `[0, n]`. -/
theorem beta_exists_fn (f : Nat → Nat) (n : Nat) :
    ∃ a b : Nat, ∀ i, i ≤ n → betaFn a b i = f i := by
  obtain ⟨a, b, hab⟩ := beta_exists ((List.range (n + 1)).map f)
  refine ⟨a, b, fun i hi => ?_⟩
  have hlen : ((List.range (n + 1)).map f).length = n + 1 := by
    rw [List.length_map, List.length_range]
  have hget : ((List.range (n + 1)).map f).get ⟨i, by omega⟩ = f i := by
    simp
  have := hab i (by omega)
  rw [hget] at this
  exact this

-- ============================================================================
-- Section 4: ⭐⭐ the first structural code predicate
-- ============================================================================

/-!
De Bruijn layout of `isNumCodeD` (free variable `0` = the candidate
code `x`):

    ex a. ex b. ex k.                 -- a = var 2, b = var 1, k = var 0; x = var 3
      β(a,b,0) = ⌜0⌝                  -- start: the code of `zero` is 1
      ∧ (∀ i < k.                     -- i = var 0; k=1, b=2, a=3, x=4
          ex v.                       -- v = var 0; i=1, k=2, b=3, a=4, x=5
            β(a,b,i) = v
            ∧ β(a,b,i+1) = 5·v + 2)   -- the successor-code step
      ∧ β(a,b,k) = x                  -- the sequence ends at x
-/

/-- ⭐⭐ **"x is the code of a numeral"**, as an honest arithmetic
    formula: a β-coded construction sequence from `⌜0⌝` by
    successor-code steps, ending at `x`. -/
def isNumCodeD : DFormula :=
  .ex (.ex (.ex (dand
    (dand
      (dbeta (.var 2) (.var 1) .zero (.succ .zero))
      (dallBelow (.var 0)
        (.ex (dand
          (dbeta (.var 4) (.var 3) (.var 1) (.var 0))
          (dbeta (.var 4) (.var 3) (.succ (.var 1))
            (.add (.mul (PATerm.numeral 5) (.var 0))
              (PATerm.numeral 2)))))))
    (dbeta (.var 2) (.var 1) (.var 0) (.var 3)))))

/-- The successor-code equation, meta level. -/
theorem numC_succ (n : Nat) : numC (n + 1) = 5 * numC n + 2 := rfl

/-- ⭐⭐ **Full correctness of the first structural predicate**: the
    formula holds exactly at numeral codes. -/
theorem isNumCodeD_evalE (ρ : Nat → Nat) :
    isNumCodeD.evalE ρ ↔ ∃ n, numC n = ρ 0 := by
  show (∃ a, ∃ b, ∃ k, (dand (dand
      (dbeta (.var 2) (.var 1) .zero (.succ .zero))
      (dallBelow (.var 0)
        (.ex (dand
          (dbeta (.var 4) (.var 3) (.var 1) (.var 0))
          (dbeta (.var 4) (.var 3) (.succ (.var 1))
            (.add (.mul (PATerm.numeral 5) (.var 0))
              (PATerm.numeral 2)))))))
    (dbeta (.var 2) (.var 1) (.var 0) (.var 3))).evalE
      (pushE k (pushE b (pushE a ρ)))) ↔ _
  constructor
  · rintro ⟨a, b, k, hbody⟩
    rw [dand_evalE, dand_evalE] at hbody
    obtain ⟨⟨hstart, hstep⟩, hfinal⟩ := hbody
    rw [dbeta_evalE] at hstart hfinal
    rw [dallBelow_evalE] at hstep
    -- start: 1 = β(a,b,0); final: ρ 0 = β(a,b,k)
    have hstart' : 1 = betaFn a b 0 := hstart
    have hfinal' : ρ 0 = betaFn a b k := hfinal
    -- the invariant: every β-value up to k is a numeral code
    have main : ∀ i, i ≤ k → ∃ m, numC m = betaFn a b i := by
      intro i
      induction i with
      | zero => intro _; exact ⟨0, hstart'⟩
      | succ i ih =>
          intro hik
          obtain ⟨m, hm⟩ := ih (by omega)
          have hi := hstep i (by show i < k; omega)
          obtain ⟨v, hv⟩ := hi
          rw [dand_evalE, dbeta_evalE, dbeta_evalE] at hv
          obtain ⟨hv1, hv2⟩ := hv
          have hv1' : v = betaFn a b i := hv1
          have hv2' : 5 * v + 2 = betaFn a b (i + 1) := hv2
          refine ⟨m + 1, ?_⟩
          rw [numC_succ, hm, ← hv1']
          exact hv2'
    obtain ⟨m, hm⟩ := main k (Nat.le_refl k)
    exact ⟨m, by rw [hm, hfinal']⟩
  · rintro ⟨n, hn⟩
    obtain ⟨a, b, hab⟩ := beta_exists_fn numC n
    refine ⟨a, b, n, ?_⟩
    rw [dand_evalE, dand_evalE]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [dbeta_evalE]
      show (1 : Nat) = betaFn a b 0
      rw [hab 0 (by omega)]
      rfl
    · rw [dallBelow_evalE]
      intro i hik
      have hik' : i < n := hik
      refine ⟨betaFn a b i, ?_⟩
      rw [dand_evalE, dbeta_evalE, dbeta_evalE]
      constructor
      · rfl
      · show 5 * betaFn a b i + 2 = betaFn a b (i + 1)
        rw [hab i (by omega), hab (i + 1) (by omega)]
        exact (numC_succ i).symm
    · rw [dbeta_evalE]
      show ρ 0 = betaFn a b n
      rw [hab n (by omega), hn]

end PNP.Meta.PA
