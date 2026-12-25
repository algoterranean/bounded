import PNP.Meta.PADSound

/-!
# Camp 4, Pitch 1: the arithmetic definability toolkit

The remaining summit — HBL3, the diagonal, internal Löb — needs the
checker relation `IsProofC` expressed as a `DFormula`. The
classical route is sequence coding: a derivation is a finite
sequence of locally-justified steps, accessed through the Gödel
β-function, which is nothing but remainder arithmetic. This file
builds the definability toolkit that route consumes, every piece a
de Bruijn formula with a proved evaluation law:

- `liftT` — index lifting, the discipline for building formulas
  with binders over open terms (`liftT_evalE`: lifting undoes an
  environment push).
- `dand` / `dor` — defined connectives (`dand_evalE`, `dor_evalE`).
- `dlt` / `dle` — order, by bounded-witness existentials
  (`dlt_evalE`, `dle_evalE`).
- `drem` — the remainder relation `a mod b = r` as ∃-plus-order
  (`drem_evalE`, exact iff for `b ≠ 0`).
- ⭐ `dbeta` — **the Gödel β-function as a formula**:
  `β(a,b,i) = a mod ((i+1)·b + 1)`, the classical sequence
  decoder, with its evaluation law (`dbeta_evalE`). Once the CRT
  existence lemma is in (Pitch 2), `∃a b` ranges over codes of
  arbitrary finite sequences and bounded quantification does the
  rest.
- `pairD` — the pairing relation as a raw polynomial equation
  (`pairD_evalE`): `pair` was chosen polynomial precisely so its
  graph is a term equation.

Everything here is a *relation symbol built from `0, S, +, ·, =`
and de Bruijn quantifiers* — the honest arithmetic the checker
formulas will be assembled from.
-/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: index lifting
-- ============================================================================

/-- Shift every de Bruijn index up by one — the adjustment for
    placing an open term under a new binder. -/
def liftT : PATerm → PATerm
  | .var n => .var (n + 1)
  | .zero => .zero
  | .succ t => .succ (liftT t)
  | .add s t => .add (liftT s) (liftT t)
  | .mul s t => .mul (liftT s) (liftT t)

/-- Lifting undoes an environment push. -/
theorem liftT_evalE (m : Nat) (ρ : Nat → Nat) :
    ∀ t : PATerm, (liftT t).evalE (pushE m ρ) = t.evalE ρ
  | .var n => rfl
  | .zero => rfl
  | .succ t => by
      show (liftT t).evalE (pushE m ρ) + 1 = t.evalE ρ + 1
      rw [liftT_evalE m ρ t]
  | .add s t => by
      show (liftT s).evalE (pushE m ρ) + (liftT t).evalE (pushE m ρ) = _
      rw [liftT_evalE m ρ s, liftT_evalE m ρ t]
      rfl
  | .mul s t => by
      show (liftT s).evalE (pushE m ρ) * (liftT t).evalE (pushE m ρ) = _
      rw [liftT_evalE m ρ s, liftT_evalE m ρ t]
      rfl

-- ============================================================================
-- Section 2: defined connectives
-- ============================================================================

/-- Conjunction, encoded. -/
def dand (A B : DFormula) : DFormula := .neg (.imp A (.neg B))

/-- Disjunction, encoded. -/
def dor (A B : DFormula) : DFormula := .imp (.neg A) B

theorem dand_evalE (A B : DFormula) (ρ : Nat → Nat) :
    (dand A B).evalE ρ ↔ A.evalE ρ ∧ B.evalE ρ := by
  show (¬ (A.evalE ρ → ¬ B.evalE ρ)) ↔ _
  constructor
  · intro h
    have hA : A.evalE ρ :=
      Classical.byContradiction (fun hnA => h (fun hA' => absurd hA' hnA))
    have hB : B.evalE ρ :=
      Classical.byContradiction (fun hnB => h (fun _ => hnB))
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩ himp
    exact himp hA hB

theorem dor_evalE (A B : DFormula) (ρ : Nat → Nat) :
    (dor A B).evalE ρ ↔ A.evalE ρ ∨ B.evalE ρ := by
  show ((¬ A.evalE ρ) → B.evalE ρ) ↔ _
  constructor
  · intro h
    rcases Classical.em (A.evalE ρ) with hA | hnA
    · exact Or.inl hA
    · exact Or.inr (h hnA)
  · intro h hnA
    rcases h with hA | hB
    · exact absurd hA hnA
    · exact hB

-- ============================================================================
-- Section 3: order
-- ============================================================================

/-- `s < t`, by witness: `∃d. s + S d = t`. -/
def dlt (s t : PATerm) : DFormula :=
  .ex (.eq (.add (liftT s) (.succ (.var 0))) (liftT t))

/-- `s ≤ t`, by witness: `∃d. s + d = t`. -/
def dle (s t : PATerm) : DFormula :=
  .ex (.eq (.add (liftT s) (.var 0)) (liftT t))

theorem dlt_evalE (s t : PATerm) (ρ : Nat → Nat) :
    (dlt s t).evalE ρ ↔ s.evalE ρ < t.evalE ρ := by
  show (∃ n, (PATerm.add (liftT s) (.succ (.var 0))).evalE (pushE n ρ) =
    (liftT t).evalE (pushE n ρ)) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    have : (liftT s).evalE (pushE n ρ) + (n + 1) =
        (liftT t).evalE (pushE n ρ) := hn
    rw [liftT_evalE n ρ s, liftT_evalE n ρ t] at this
    omega
  · intro h
    refine ⟨t.evalE ρ - s.evalE ρ - 1, ?_⟩
    show (liftT s).evalE _ + (t.evalE ρ - s.evalE ρ - 1 + 1) =
      (liftT t).evalE _
    rw [liftT_evalE _ ρ s, liftT_evalE _ ρ t]
    omega

theorem dle_evalE (s t : PATerm) (ρ : Nat → Nat) :
    (dle s t).evalE ρ ↔ s.evalE ρ ≤ t.evalE ρ := by
  show (∃ n, (PATerm.add (liftT s) (.var 0)).evalE (pushE n ρ) =
    (liftT t).evalE (pushE n ρ)) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    have : (liftT s).evalE (pushE n ρ) + n =
        (liftT t).evalE (pushE n ρ) := hn
    rw [liftT_evalE n ρ s, liftT_evalE n ρ t] at this
    omega
  · intro h
    refine ⟨t.evalE ρ - s.evalE ρ, ?_⟩
    show (liftT s).evalE _ + (t.evalE ρ - s.evalE ρ) = (liftT t).evalE _
    rw [liftT_evalE _ ρ s, liftT_evalE _ ρ t]
    omega

-- ============================================================================
-- Section 4: remainder, and the Gödel β-function
-- ============================================================================

/-- The remainder relation `a mod b = r`: a division witness plus
    the order constraint. -/
def drem (a b r : PATerm) : DFormula :=
  dand (.ex (.eq (liftT a) (.add (.mul (liftT b) (.var 0)) (liftT r))))
    (dlt r b)

theorem drem_evalE (a b r : PATerm) (ρ : Nat → Nat)
    (hb : b.evalE ρ ≠ 0) :
    (drem a b r).evalE ρ ↔ r.evalE ρ = a.evalE ρ % b.evalE ρ := by
  unfold drem
  rw [dand_evalE]
  constructor
  · rintro ⟨⟨q, hq⟩, hlt⟩
    have hq' : a.evalE ρ = b.evalE ρ * q + r.evalE ρ := by
      have : (liftT a).evalE (pushE q ρ) =
          (liftT b).evalE (pushE q ρ) * q + (liftT r).evalE (pushE q ρ) := hq
      rwa [liftT_evalE q ρ a, liftT_evalE q ρ b, liftT_evalE q ρ r] at this
    have hlt' : r.evalE ρ < b.evalE ρ := (dlt_evalE r b ρ).mp hlt
    rw [hq', Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt']
  · intro h
    constructor
    · refine ⟨a.evalE ρ / b.evalE ρ, ?_⟩
      show (liftT a).evalE _ =
        (liftT b).evalE _ * (a.evalE ρ / b.evalE ρ) + (liftT r).evalE _
      rw [liftT_evalE _ ρ a, liftT_evalE _ ρ b, liftT_evalE _ ρ r, h]
      exact (Nat.div_add_mod (a.evalE ρ) (b.evalE ρ)).symm
    · apply (dlt_evalE r b ρ).mpr
      rw [h]
      exact Nat.mod_lt _ (by omega)

/-- The β-function value, meta level: `β(a,b,i) = a mod ((i+1)·b + 1)`. -/
def betaFn (a b i : Nat) : Nat := a % ((i + 1) * b + 1)

/-- ⭐ **The Gödel β-function as a formula**: `x = β(a, b, i)`. The
    classical finite-sequence decoder, in `0, S, +, ·, =, ∃`. -/
def dbeta (a b i x : PATerm) : DFormula :=
  drem a (.succ (.mul (.succ i) b)) x

theorem dbeta_evalE (a b i x : PATerm) (ρ : Nat → Nat) :
    (dbeta a b i x).evalE ρ ↔
      x.evalE ρ = betaFn (a.evalE ρ) (b.evalE ρ) (i.evalE ρ) := by
  have hshape : (PATerm.succ (.mul (.succ i) b)).evalE ρ =
      (i.evalE ρ + 1) * b.evalE ρ + 1 := rfl
  have := drem_evalE a (.succ (.mul (.succ i) b)) x ρ (by rw [hshape]; omega)
  unfold dbeta
  rw [this, hshape]
  exact Iff.rfl

-- ============================================================================
-- Section 5: the pairing relation
-- ============================================================================

/-- The pairing relation `pair x y = z`, as the raw polynomial
    equation `(x+y+1)·(x+y+1) + y = z` — `pair` was chosen
    polynomial precisely so its graph is a term equation. -/
def pairD (x y z : PATerm) : DFormula :=
  .eq (.add (.mul (.add (.add x y) (.succ .zero))
    (.add (.add x y) (.succ .zero))) y) z

theorem pairD_evalE (x y z : PATerm) (ρ : Nat → Nat) :
    (pairD x y z).evalE ρ ↔
      pair (x.evalE ρ) (y.evalE ρ) = z.evalE ρ := by
  show ((x.evalE ρ + y.evalE ρ + (0 + 1)) *
      (x.evalE ρ + y.evalE ρ + (0 + 1)) + y.evalE ρ = z.evalE ρ) ↔ _
  unfold pair
  constructor
  · intro h
    omega
  · intro h
    omega

end PNP.Meta.PA
