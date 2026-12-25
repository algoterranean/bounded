import PNP.Meta.PATerms

/-! Faithful natural-number codes for arithmetic terms, extracted from the
historical coding module. These are computable codes and round trips; their
magnitudes are not used as binary proof lengths. -/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: Cantor Pairing
-- ============================================================================

/-- **Pairing function.** `pair x y := (x + y + 1)² + y`.

    A squared-displacement pairing — injective on `ℕ × ℕ` but not
    bijective (it skips ranges). Chosen over Cantor pairing because
    injectivity is provable from the squaring inequalities alone
    (no `Nat.div` reasoning needed). See `pair_injective` below.

    Used as the binary-constructor encoding for `add`, `mul`, `imp`,
    etc. -/
def pair (x y : Nat) : Nat := (x + y + 1) * (x + y + 1) + y

/-- **`(a+1)² = a² + a + a + 1`.** Expansion of the successor square,
    used in `pair_injective`'s gap-of-one argument. -/
theorem succ_sq (a : Nat) :
    (a + 1) * (a + 1) = a * a + a + a + 1 := by
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

/-- **Injectivity of the pairing function.**

    From `pair x y = pair x' y'` conclude `x = x' ∧ y = y'`.

    Proof outline: let `a = x + y + 1`, `b = x' + y' + 1`. From
    `a² + y = b² + y'` plus `y < a` and `y' < b`, neither `a < b`
    nor `b < a` can hold (squaring strictly separates the values:
    `a² + y < (a+1)² ≤ b² ≤ b² + y'`). Hence `a = b`, giving
    `y = y'`, and then `x = x'`. -/
theorem pair_injective : ∀ {x y x' y' : Nat},
    pair x y = pair x' y' → x = x' ∧ y = y' := by
  intro x y x' y' h
  have h_unfolded : (x + y + 1) * (x + y + 1) + y =
      (x' + y' + 1) * (x' + y' + 1) + y' := h
  -- Splitting on the trichotomy of `x + y + 1` vs `x' + y' + 1`.
  have h_a_eq : x + y + 1 = x' + y' + 1 := by
    match Nat.lt_trichotomy (x + y + 1) (x' + y' + 1) with
    | Or.inl h_lt =>
        -- a < b ⇒ (a+1) ≤ b ⇒ (a+1)² ≤ b²; combined with (a+1)² = a²+2a+1
        -- and a² + y = b² + y', this is contradictory.
        exfalso
        have h_succ_le : x + y + 1 + 1 ≤ x' + y' + 1 := h_lt
        have h_sq_le : (x + y + 1 + 1) * (x + y + 1 + 1) ≤
            (x' + y' + 1) * (x' + y' + 1) :=
          Nat.mul_le_mul h_succ_le h_succ_le
        have h_expand : (x + y + 1 + 1) * (x + y + 1 + 1) =
            (x + y + 1) * (x + y + 1) + (x + y + 1) + (x + y + 1) + 1 :=
          succ_sq (x + y + 1)
        omega
    | Or.inr (Or.inl h_eq) => exact h_eq
    | Or.inr (Or.inr h_gt) =>
        exfalso
        have h_succ_le : x' + y' + 1 + 1 ≤ x + y + 1 := h_gt
        have h_sq_le : (x' + y' + 1 + 1) * (x' + y' + 1 + 1) ≤
            (x + y + 1) * (x + y + 1) :=
          Nat.mul_le_mul h_succ_le h_succ_le
        have h_expand : (x' + y' + 1 + 1) * (x' + y' + 1 + 1) =
            (x' + y' + 1) * (x' + y' + 1) + (x' + y' + 1) + (x' + y' + 1) + 1 :=
          succ_sq (x' + y' + 1)
        omega
  have h_y : y = y' := by
    have h_sq_eq :
        (x + y + 1) * (x + y + 1) = (x' + y' + 1) * (x' + y' + 1) := by
      rw [h_a_eq]
    omega
  have h_x : x = x' := by omega
  exact ⟨h_x, h_y⟩

-- ============================================================================
-- Section 1b: Inverse of Pairing — `intSqrt` and `unpair`
--
-- Layer A.1 foundation: to decode Gödel numbers back to syntax trees,
-- we need the inverse of `pair`. Given `v = (x+y+1)² + y` with `y < x+y+1`,
-- recover `(x, y)` via:
--   - `s := intSqrt v` (integer square root: largest s with s² ≤ v)
--   - `r := v - s²`
--   - if `r < s`: valid pair, with `y = r`, `x = s - r - 1`.
-- ============================================================================

/-- **Integer square root**: largest `s` with `s² ≤ n`.

    Defined by structural recursion on `n`: `intSqrt (n+1)` is either
    `intSqrt n` or `intSqrt n + 1`, depending on whether the next
    candidate `(intSqrt n + 1)²` fits in `n+1`. -/
def intSqrt : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let s := intSqrt n
    if (s + 1) * (s + 1) ≤ n + 1 then s + 1 else s

/-- **`intSqrt n` squared is ≤ n.** -/
theorem intSqrt_sq_le : ∀ (n : Nat), intSqrt n * intSqrt n ≤ n
  | 0     => by show 0 ≤ 0; exact Nat.le_refl _
  | n + 1 => by
      show (intSqrt (n + 1)) * (intSqrt (n + 1)) ≤ n + 1
      unfold intSqrt
      by_cases h : (intSqrt n + 1) * (intSqrt n + 1) ≤ n + 1
      · simp [h]
      · simp [h]
        have ih := intSqrt_sq_le n
        omega

/-- **`(intSqrt n + 1)² > n`**: the next candidate exceeds `n`. -/
theorem intSqrt_succ_sq_gt : ∀ (n : Nat), n < (intSqrt n + 1) * (intSqrt n + 1)
  | 0 => by show 0 < 1; decide
  | n + 1 => by
      show n + 1 < (intSqrt (n + 1) + 1) * (intSqrt (n + 1) + 1)
      unfold intSqrt
      by_cases h : (intSqrt n + 1) * (intSqrt n + 1) ≤ n + 1
      · simp [h]
        -- intSqrt (n+1) = intSqrt n + 1. Want: n + 1 < (intSqrt n + 2)^2.
        -- (intSqrt n + 2)^2 = (intSqrt n + 1)^2 + 2*(intSqrt n + 1) + 1
        -- ≥ (intSqrt n + 1)^2 + 1 > n + 1? Not immediately; we have h.
        -- Use: n < (intSqrt n + 1)^2 + 2*(intSqrt n + 1) + 1 - 1 = ...
        -- Better: use IH on n+1 doesn't help (circular).
        -- Direct: (a+2)^2 = a^2 + 4a + 4 > a^2 + a + a + 1 = (a+1)^2 for a ≥ 0... wait we need > n+1.
        -- We know (intSqrt n + 1)^2 ≤ n + 1 (from h). We need (intSqrt n + 2)^2 > n + 1.
        -- (intSqrt n + 2)^2 = (intSqrt n + 1)^2 + 2*(intSqrt n + 1) + 1 ≥ (intSqrt n + 1)^2 + 1.
        -- If (intSqrt n + 1)^2 = n + 1, then (intSqrt n + 2)^2 ≥ n + 2 > n + 1. ✓
        -- If (intSqrt n + 1)^2 < n + 1, then we'd need more. Actually we have h : ≤ n+1,
        -- and previous IH: n < (intSqrt n + 1)^2. Combining: (intSqrt n + 1)^2 ∈ {n, n+1}? Wait...
        -- We have IH at n: n < (intSqrt n + 1)^2, so (intSqrt n + 1)^2 ≥ n + 1.
        -- And h: (intSqrt n + 1)^2 ≤ n + 1. So (intSqrt n + 1)^2 = n + 1.
        -- Then (intSqrt n + 2)^2 = (intSqrt n + 1)^2 + 2(intSqrt n + 1) + 1 = n + 1 + 2(intSqrt n + 1) + 1 ≥ n + 3 > n + 1. ✓
        have ih : n < (intSqrt n + 1) * (intSqrt n + 1) := intSqrt_succ_sq_gt n
        have h_eq : (intSqrt n + 1) * (intSqrt n + 1) = n + 1 := by omega
        -- Want: n + 1 < (intSqrt n + 2) * (intSqrt n + 2)
        -- = (intSqrt n + 1)^2 + 2*(intSqrt n + 1) + 1
        -- = (n + 1) + 2*(intSqrt n + 1) + 1
        have h_expand : (intSqrt n + 1 + 1) * (intSqrt n + 1 + 1) =
            (intSqrt n + 1) * (intSqrt n + 1) + (intSqrt n + 1) + (intSqrt n + 1) + 1 :=
          succ_sq (intSqrt n + 1)
        omega
      · simp [h]
        -- intSqrt (n+1) = intSqrt n. Want: n + 1 < (intSqrt n + 1)^2.
        -- From h (¬ (intSqrt n + 1)^2 ≤ n + 1): (intSqrt n + 1)^2 > n + 1. ✓
        omega

/-- **Round-trip of intSqrt at perfect squares + offset**: if `r < s`
    (so `s² + r < (s+1)²`), then `intSqrt (s² + r) = s`. -/
theorem intSqrt_unique (s r : Nat) (h_r : r ≤ 2 * s) :
    intSqrt (s * s + r) = s := by
  -- Uniqueness from the bracket: s² ≤ v < (s+1)² implies intSqrt v = s.
  -- Combine with `intSqrt_sq_le` and `intSqrt_succ_sq_gt`.
  have h_lower : s * s ≤ s * s + r := Nat.le_add_right _ _
  have h_upper : s * s + r < (s + 1) * (s + 1) := by
    have h_succ_sq : (s + 1) * (s + 1) = s * s + s + s + 1 := succ_sq s
    omega
  -- Now show intSqrt is monotonic enough to give us s.
  -- intSqrt is monotonic (intSqrt n ≤ intSqrt (n+1) ≤ intSqrt n + 1).
  -- Suppose intSqrt (s² + r) = t. Then t² ≤ s² + r and (t+1)² > s² + r.
  -- (t+1)² > s² + r ≥ s²: so t + 1 > s (since x² > y² implies x > y for nonneg).
  -- t² ≤ s² + r < (s+1)²: so t < s + 1, i.e., t ≤ s.
  -- Combine: s - 1 < t ≤ s, so t = s (if s ≥ 1) or t = 0 (if s = 0).
  let t := intSqrt (s * s + r)
  have h_t_sq_le : t * t ≤ s * s + r := intSqrt_sq_le _
  have h_t_succ_gt : s * s + r < (t + 1) * (t + 1) := intSqrt_succ_sq_gt _
  -- t * t ≤ s² + r < (s+1)², so t² < (s+1)², so t < s + 1, so t ≤ s.
  have h_t_le_s : t ≤ s := by
    have h1 : t * t < (s + 1) * (s + 1) := Nat.lt_of_le_of_lt h_t_sq_le h_upper
    -- Contrapose: if s < t, then (s+1)*(s+1) ≤ t*t, contradiction with h1.
    match Nat.lt_or_ge s t with
    | Or.inl h_lt =>
        exfalso
        have h_succ_le : s + 1 ≤ t := h_lt
        have h_sq : (s + 1) * (s + 1) ≤ t * t := Nat.mul_le_mul h_succ_le h_succ_le
        omega
    | Or.inr h_ge => exact h_ge
  -- s² ≤ s² + r < (t+1)², so s² < (t+1)², so s < t + 1, so s ≤ t.
  have h_s_le_t : s ≤ t := by
    have h1 : s * s < (t + 1) * (t + 1) := Nat.lt_of_le_of_lt h_lower h_t_succ_gt
    match Nat.lt_or_ge t s with
    | Or.inl h_lt =>
        exfalso
        have h_succ_le : t + 1 ≤ s := h_lt
        have h_sq : (t + 1) * (t + 1) ≤ s * s := Nat.mul_le_mul h_succ_le h_succ_le
        omega
    | Or.inr h_ge => exact h_ge
  show intSqrt (s * s + r) = s
  exact Nat.le_antisymm h_t_le_s h_s_le_t

/-- **Inverse of `pair`**: given `v`, attempt to recover `(x, y)` with
    `pair x y = v`. Returns `none` when `v` is not in the image of `pair`. -/
def unpair (v : Nat) : Option (Nat × Nat) :=
  let s := intSqrt v
  let r := v - s * s
  if r < s then some (s - r - 1, r) else none

/-- **Components of `unpair` are strictly less than the input.**

    Used as termination measure for `decodeTerm`, `decodeFormula`, and
    `decodeProof`: recursive sub-decodes operate on the projection values
    `a`, `b` from `unpair (val) = some (a, b)`, which are bounded above
    by `val`. -/
theorem unpair_lt {v a b : Nat} (h : unpair v = some (a, b)) :
    a < v ∧ b < v := by
  unfold unpair at h
  by_cases h_cond : v - intSqrt v * intSqrt v < intSqrt v
  · rw [if_pos h_cond] at h
    have h_eq :
        (intSqrt v - (v - intSqrt v * intSqrt v) - 1, v - intSqrt v * intSqrt v)
        = (a, b) :=
      Option.some.inj h
    obtain ⟨h_a, h_b⟩ := Prod.mk.inj h_eq
    -- r < s and r ≥ 0, so s > 0. s² ≤ v with s ≥ 1 gives s ≤ v.
    have h_s_pos : 1 ≤ intSqrt v := by
      have h_r_nn : 0 ≤ v - intSqrt v * intSqrt v := Nat.zero_le _
      omega
    have h_sq_le : intSqrt v * intSqrt v ≤ v := intSqrt_sq_le v
    have h_s_le_v : intSqrt v ≤ v := by
      have : intSqrt v * 1 ≤ intSqrt v * intSqrt v :=
        Nat.mul_le_mul_left _ h_s_pos
      omega
    refine ⟨?_, ?_⟩
    · rw [← h_a]; omega
    · rw [← h_b]; omega
  · rw [if_neg h_cond] at h
    exact absurd h (by simp)

/-- **Round-trip: `unpair (pair x y) = some (x, y)`.** -/
theorem unpair_pair (x y : Nat) : unpair (pair x y) = some (x, y) := by
  show (if (x + y + 1) * (x + y + 1) + y - intSqrt ((x + y + 1) * (x + y + 1) + y)
           * intSqrt ((x + y + 1) * (x + y + 1) + y)
          < intSqrt ((x + y + 1) * (x + y + 1) + y) then
         some (intSqrt ((x + y + 1) * (x + y + 1) + y) -
                 ((x + y + 1) * (x + y + 1) + y - intSqrt ((x + y + 1) * (x + y + 1) + y)
                    * intSqrt ((x + y + 1) * (x + y + 1) + y)) - 1,
               (x + y + 1) * (x + y + 1) + y - intSqrt ((x + y + 1) * (x + y + 1) + y)
                  * intSqrt ((x + y + 1) * (x + y + 1) + y))
        else none) = some (x, y)
  have h_sqrt : intSqrt ((x + y + 1) * (x + y + 1) + y) = x + y + 1 := by
    apply intSqrt_unique; omega
  rw [h_sqrt]
  have h_lt : y < x + y + 1 := by omega
  have h_sub : (x + y + 1) * (x + y + 1) + y - (x + y + 1) * (x + y + 1) = y := by omega
  rw [h_sub, if_pos h_lt]
  have h_x : x + y + 1 - y - 1 = x := by omega
  rw [h_x]

-- ============================================================================
-- Section 1c: Decoding Nat back to PATerm
--
-- Inverts `gnumTerm`: given a Nat `v`, attempts to decode it as a PATerm.
-- Returns `none` when `v` is not in the image of `gnumTerm` (or, for
-- HOAS-like edge cases, when the encoding doesn't uniquely identify a
-- term — none here for the propositional/term fragment).
-- ============================================================================

/-- **Decoder for `PATerm`.** Inverse of `gnumTerm`: matches on the
    constructor tag (residue mod 5) and recursively decodes sub-numbers.

    Termination: each recursive call operates on `v / 5` (strictly less
    than `v` for `v ≥ 1`) or on a projection of `unpair (v / 5)` (also
    strictly less, by `unpair_lt`). -/
def decodeTerm : Nat → Option PATerm
  | 0 => some (.var 0)
  | v + 1 =>
    let val := (v + 1) / 5
    if h0 : (v + 1) % 5 = 0 then some (.var val)
    else if h1 : (v + 1) % 5 = 1 then
      if val = 0 then some .zero else none
    else if h2 : (v + 1) % 5 = 2 then
      have h_lt : val < v + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      (decodeTerm val).map .succ
    else if h3 : (v + 1) % 5 = 3 then
      have h_lt : val < v + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      match h_u : unpair val with
      | some (a, b) =>
        have h_ab := unpair_lt h_u
        have h_a_lt : a < v + 1 := Nat.lt_trans h_ab.1 h_lt
        have h_b_lt : b < v + 1 := Nat.lt_trans h_ab.2 h_lt
        match decodeTerm a, decodeTerm b with
        | some t1, some t2 => some (.add t1 t2)
        | _, _ => none
      | none => none
    else if h4 : (v + 1) % 5 = 4 then
      have h_lt : val < v + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      match h_u : unpair val with
      | some (a, b) =>
        have h_ab := unpair_lt h_u
        have h_a_lt : a < v + 1 := Nat.lt_trans h_ab.1 h_lt
        have h_b_lt : b < v + 1 := Nat.lt_trans h_ab.2 h_lt
        match decodeTerm a, decodeTerm b with
        | some t1, some t2 => some (.mul t1 t2)
        | _, _ => none
      | none => none
    else none

-- (The `decodeTerm_gnumTerm` round-trip theorem is placed after Section 2,
-- where `gnumTerm` is defined.)

-- ============================================================================
-- Section 2: Gödel Numbers (Lean Nat form)
-- ============================================================================

/-- **Gödel number of a `PATerm`** (Lean `Nat`-valued). -/
def gnumTerm : PATerm → Nat
  | .var k      => 5 * k + 0
  | .zero       => 5 * 0 + 1
  | .succ t     => 5 * gnumTerm t + 2
  | .add t₁ t₂  => 5 * pair (gnumTerm t₁) (gnumTerm t₂) + 3
  | .mul t₁ t₂  => 5 * pair (gnumTerm t₁) (gnumTerm t₂) + 4

/-- **`gnumTerm` is mod-5-tagged by constructor.** Each constructor's
    output lands in a distinct mod-5 residue class:
    - `var` → 0, `zero` → 1, `succ` → 2, `add` → 3, `mul` → 4. -/
theorem gnumTerm_mod_five (t : PATerm) :
    gnumTerm t % 5 =
      match t with
      | .var _      => 0
      | .zero       => 1
      | .succ _     => 2
      | .add _ _    => 3
      | .mul _ _    => 4 := by
  cases t with
  | var k => show (5 * k + 0) % 5 = 0; omega
  | zero => show (5 * 0 + 1) % 5 = 1; decide
  | succ t' => show (5 * gnumTerm t' + 2) % 5 = 2; omega
  | add t₁ t₂ =>
      show (5 * pair (gnumTerm t₁) (gnumTerm t₂) + 3) % 5 = 3; omega
  | mul t₁ t₂ =>
      show (5 * pair (gnumTerm t₁) (gnumTerm t₂) + 4) % 5 = 4; omega

/-- **`gnumTerm` is injective.** Proven by structural induction;
    constructor disjointness is by mod-5; the binary cases reduce to
    `pair_injective`. -/
theorem gnumTerm_injective : ∀ (s t : PATerm),
    gnumTerm s = gnumTerm t → s = t := by
  intro s
  induction s with
  | var k =>
    intro t h
    cases t with
    | var k' =>
      have : 5 * k + 0 = 5 * k' + 0 := h
      have : k = k' := by omega
      rw [this]
    | zero =>
      exfalso
      have hs : gnumTerm (PATerm.var k) % 5 = 0 := gnumTerm_mod_five _
      have ht : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | succ t' =>
      exfalso
      have hs : gnumTerm (PATerm.var k) % 5 = 0 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.succ t') % 5 = 2 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | add t₁ t₂ =>
      exfalso
      have hs : gnumTerm (PATerm.var k) % 5 = 0 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.add t₁ t₂) % 5 = 3 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | mul t₁ t₂ =>
      exfalso
      have hs : gnumTerm (PATerm.var k) % 5 = 0 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.mul t₁ t₂) % 5 = 4 := gnumTerm_mod_five _
      rw [h] at hs
      omega
  | zero =>
    intro t h
    cases t with
    | var k' =>
      exfalso
      have hs : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.var k') % 5 = 0 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | zero => rfl
    | succ t' =>
      exfalso
      have hs : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.succ t') % 5 = 2 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | add t₁ t₂ =>
      exfalso
      have hs : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.add t₁ t₂) % 5 = 3 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | mul t₁ t₂ =>
      exfalso
      have hs : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.mul t₁ t₂) % 5 = 4 := gnumTerm_mod_five _
      rw [h] at hs
      omega
  | succ s' ih =>
    intro t h
    cases t with
    | var k' =>
      exfalso
      have hs : gnumTerm (PATerm.succ s') % 5 = 2 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.var k') % 5 = 0 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | zero =>
      exfalso
      have hs : gnumTerm (PATerm.succ s') % 5 = 2 := gnumTerm_mod_five _
      have ht : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | succ t' =>
      have heq : 5 * gnumTerm s' + 2 = 5 * gnumTerm t' + 2 := h
      have : gnumTerm s' = gnumTerm t' := by omega
      rw [ih t' this]
    | add t₁ t₂ =>
      exfalso
      have hs : gnumTerm (PATerm.succ s') % 5 = 2 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.add t₁ t₂) % 5 = 3 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | mul t₁ t₂ =>
      exfalso
      have hs : gnumTerm (PATerm.succ s') % 5 = 2 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.mul t₁ t₂) % 5 = 4 := gnumTerm_mod_five _
      rw [h] at hs
      omega
  | add s₁ s₂ ih₁ ih₂ =>
    intro t h
    cases t with
    | var k' =>
      exfalso
      have hs : gnumTerm (PATerm.add s₁ s₂) % 5 = 3 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.var k') % 5 = 0 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | zero =>
      exfalso
      have hs : gnumTerm (PATerm.add s₁ s₂) % 5 = 3 := gnumTerm_mod_five _
      have ht : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | succ t' =>
      exfalso
      have hs : gnumTerm (PATerm.add s₁ s₂) % 5 = 3 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.succ t') % 5 = 2 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | add t₁ t₂ =>
      have heq : 5 * pair (gnumTerm s₁) (gnumTerm s₂) + 3 =
          5 * pair (gnumTerm t₁) (gnumTerm t₂) + 3 := h
      have h_pair : pair (gnumTerm s₁) (gnumTerm s₂) =
          pair (gnumTerm t₁) (gnumTerm t₂) := by omega
      obtain ⟨h₁, h₂⟩ := pair_injective h_pair
      rw [ih₁ t₁ h₁, ih₂ t₂ h₂]
    | mul t₁ t₂ =>
      exfalso
      have hs : gnumTerm (PATerm.add s₁ s₂) % 5 = 3 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.mul t₁ t₂) % 5 = 4 := gnumTerm_mod_five _
      rw [h] at hs
      omega
  | mul s₁ s₂ ih₁ ih₂ =>
    intro t h
    cases t with
    | var k' =>
      exfalso
      have hs : gnumTerm (PATerm.mul s₁ s₂) % 5 = 4 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.var k') % 5 = 0 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | zero =>
      exfalso
      have hs : gnumTerm (PATerm.mul s₁ s₂) % 5 = 4 := gnumTerm_mod_five _
      have ht : gnumTerm PATerm.zero % 5 = 1 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | succ t' =>
      exfalso
      have hs : gnumTerm (PATerm.mul s₁ s₂) % 5 = 4 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.succ t') % 5 = 2 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | add t₁ t₂ =>
      exfalso
      have hs : gnumTerm (PATerm.mul s₁ s₂) % 5 = 4 := gnumTerm_mod_five _
      have ht : gnumTerm (PATerm.add t₁ t₂) % 5 = 3 := gnumTerm_mod_five _
      rw [h] at hs
      omega
    | mul t₁ t₂ =>
      have heq : 5 * pair (gnumTerm s₁) (gnumTerm s₂) + 4 =
          5 * pair (gnumTerm t₁) (gnumTerm t₂) + 4 := h
      have h_pair : pair (gnumTerm s₁) (gnumTerm s₂) =
          pair (gnumTerm t₁) (gnumTerm t₂) := by omega
      obtain ⟨h₁, h₂⟩ := pair_injective h_pair
      rw [ih₁ t₁ h₁, ih₂ t₂ h₂]

/-- **Round-trip: `decodeTerm (gnumTerm t) = some t`.**

    Confirms `decodeTerm` is a left-inverse of `gnumTerm` on the term
    fragment. The proof case-analyzes on the term constructor; each case
    rewrites `gnumTerm t` into `_ + 1` form, applies `unfold decodeTerm`
    to expose the dite chain, then uses explicit `dif_pos` / `dif_neg`
    rewrites (since `↓reduceDIte` doesn't fire on Nat-eq dites with
    symbolic operands like `(5 * gnumTerm t' + 1 + 1) % 5 = 0`). The
    binary cases additionally invoke `unpair_pair`. -/
theorem decodeTerm_gnumTerm : ∀ (t : PATerm), decodeTerm (gnumTerm t) = some t
  | .var 0 => by
      show decodeTerm 0 = some (.var 0)
      unfold decodeTerm
      rfl
  | .var (k + 1) => by
      show decodeTerm (5 * (k + 1) + 0) = some (.var (k + 1))
      have h_eq : 5 * (k + 1) + 0 = (5 * k + 4) + 1 := by omega
      rw [h_eq]
      unfold decodeTerm
      have h_mod : (5 * k + 4 + 1) % 5 = 0 := by omega
      have h_div : (5 * k + 4 + 1) / 5 = k + 1 := by omega
      simp only [dif_pos h_mod, h_div]
  | .zero => by
      show decodeTerm (5 * 0 + 1) = some .zero
      show decodeTerm 1 = some .zero
      unfold decodeTerm
      have h_mod : (0 + 1) % 5 = 1 := by decide
      have h_div : (0 + 1) / 5 = 0 := by decide
      have h0 : ¬ ((0 + 1) % 5 = 0) := by decide
      simp only [dif_neg h0, h_div]
      rfl
  | .succ t' => by
      show decodeTerm (5 * gnumTerm t' + 2) = some (.succ t')
      have h_eq : 5 * gnumTerm t' + 2 = (5 * gnumTerm t' + 1) + 1 := by omega
      rw [h_eq]
      unfold decodeTerm
      have h_mod : (5 * gnumTerm t' + 1 + 1) % 5 = 2 := by omega
      have h_div : (5 * gnumTerm t' + 1 + 1) / 5 = gnumTerm t' := by omega
      have h0 : ¬ ((5 * gnumTerm t' + 1 + 1) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumTerm t' + 1 + 1) % 5 = 1) := by omega
      have ih := decodeTerm_gnumTerm t'
      simp only [dif_neg h0, dif_neg h1, dif_pos h_mod, h_div, ih, Option.map]
  | .add t1 t2 => by
      show decodeTerm (5 * pair (gnumTerm t1) (gnumTerm t2) + 3) = some (.add t1 t2)
      have h_eq : 5 * pair (gnumTerm t1) (gnumTerm t2) + 3 =
          (5 * pair (gnumTerm t1) (gnumTerm t2) + 2) + 1 := by omega
      rw [h_eq]
      unfold decodeTerm
      have h_mod : (5 * pair (gnumTerm t1) (gnumTerm t2) + 2 + 1) % 5 = 3 := by omega
      have h_div : (5 * pair (gnumTerm t1) (gnumTerm t2) + 2 + 1) / 5 =
          pair (gnumTerm t1) (gnumTerm t2) := by omega
      have h0 : ¬ ((5 * pair (gnumTerm t1) (gnumTerm t2) + 2 + 1) % 5 = 0) := by omega
      have h1 : ¬ ((5 * pair (gnumTerm t1) (gnumTerm t2) + 2 + 1) % 5 = 1) := by omega
      have h2 : ¬ ((5 * pair (gnumTerm t1) (gnumTerm t2) + 2 + 1) % 5 = 2) := by omega
      simp only [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h_mod]
      -- Goal still has unpair ((5*pair+2+1)/5). Case-split on it to expose the match.
      have h_unp_eq : unpair ((5 * pair (gnumTerm t1) (gnumTerm t2) + 2 + 1) / 5) =
          some (gnumTerm t1, gnumTerm t2) := by rw [h_div]; exact unpair_pair _ _
      have ih1 := decodeTerm_gnumTerm t1
      have ih2 := decodeTerm_gnumTerm t2
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [ih1, ih2]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)
  | .mul t1 t2 => by
      show decodeTerm (5 * pair (gnumTerm t1) (gnumTerm t2) + 4) = some (.mul t1 t2)
      have h_eq : 5 * pair (gnumTerm t1) (gnumTerm t2) + 4 =
          (5 * pair (gnumTerm t1) (gnumTerm t2) + 3) + 1 := by omega
      rw [h_eq]
      unfold decodeTerm
      have h_mod : (5 * pair (gnumTerm t1) (gnumTerm t2) + 3 + 1) % 5 = 4 := by omega
      have h_div : (5 * pair (gnumTerm t1) (gnumTerm t2) + 3 + 1) / 5 =
          pair (gnumTerm t1) (gnumTerm t2) := by omega
      have h0 : ¬ ((5 * pair (gnumTerm t1) (gnumTerm t2) + 3 + 1) % 5 = 0) := by omega
      have h1 : ¬ ((5 * pair (gnumTerm t1) (gnumTerm t2) + 3 + 1) % 5 = 1) := by omega
      have h2 : ¬ ((5 * pair (gnumTerm t1) (gnumTerm t2) + 3 + 1) % 5 = 2) := by omega
      have h3 : ¬ ((5 * pair (gnumTerm t1) (gnumTerm t2) + 3 + 1) % 5 = 3) := by omega
      simp only [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h_mod]
      have h_unp_eq : unpair ((5 * pair (gnumTerm t1) (gnumTerm t2) + 3 + 1) / 5) =
          some (gnumTerm t1, gnumTerm t2) := by rw [h_div]; exact unpair_pair _ _
      have ih1 := decodeTerm_gnumTerm t1
      have ih2 := decodeTerm_gnumTerm t2
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [ih1, ih2]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)

/-- **Gödel numeral of a `PATerm`** as a `PATerm` itself.

    Lifts `gnumTerm`'s `Nat` output to a closed PA term via
    `PATerm.numeral`. This is the object that appears inside PA when
    formalizing "PA proves `φ`" as a quantification over the term
    encoding `gnumPATerm φ`. -/
def gnumPATerm (t : PATerm) : PATerm := PATerm.numeral (gnumTerm t)

/-- **PA-level pairing**: `pairTerm a b = (a + b + 1)² + b` as a `PATerm`.
    Mirrors the Nat-level `pair` function via the eval bridge. -/
def pairTerm (a b : PATerm) : PATerm :=
  .add (.mul (.succ (.add a b)) (.succ (.add a b))) b

/-- **`pairTerm` mirrors `pair`**: evaluating the PA-level pair gives the
    Nat-level pair of the evaluated components. -/
theorem pairTerm_eval (a b : PATerm) :
    (pairTerm a b).eval = pair a.eval b.eval := rfl

/-- **`pairTerm` of numerals reduces to `pair`.** -/
theorem pairTerm_numeral (m n : Nat) :
    (pairTerm (PATerm.numeral m) (PATerm.numeral n)).eval = pair m n := by
  rw [pairTerm_eval, PATerm.numeral_eval, PATerm.numeral_eval]

end PNP.Meta.PA
