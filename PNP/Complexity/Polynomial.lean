/-!
# Polynomials over `Nat`

We represent a polynomial as the list of its coefficients, low-degree first:
`[a₀, a₁, ..., aₙ]` denotes `a₀ + a₁·x + a₂·x² + ... + aₙ·xⁿ`. The empty
list is the zero polynomial.

This representation is not unique — `[1, 0]` and `[1]` both denote the
polynomial `1` — but the `eval` semantics doesn't care, which is all we
need for using polynomials as time bounds.

## Key Operations
- `eval p x` — evaluate `p` at `x` via Horner's scheme.
- `add p q` — coefficient-wise addition.
- `mul p q` — convolution (Cauchy product).
- `compose p q` — `(compose p q)(x) = p(q(x))`.

Each operation has a corresponding `eval_*` theorem stating that the
algebraic operation on polynomials matches the obvious operation on `Nat`.
-/

namespace PNP.Complexity

-- ============================================================================
-- Section 1: Representation and Evaluation
-- ============================================================================

/-- A polynomial is its list of coefficients, low-degree first. -/
def Polynomial := List Nat

namespace Polynomial

/-- Evaluate via Horner's rule: `[a₀, a₁, a₂] x = a₀ + x·(a₁ + x·(a₂ + x·0))`. -/
def eval : Polynomial → Nat → Nat
  | [],       _ => 0
  | a :: rest, x => a + x * eval rest x

-- ============================================================================
-- Section 2: Arithmetic Helper
-- ============================================================================

/-- Swap the middle two summands of a four-term sum. -/
private theorem add_swap_middle (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

-- ============================================================================
-- Section 3: Addition
-- ============================================================================

/-- Coefficient-wise addition (zero-extending the shorter polynomial). -/
def add : Polynomial → Polynomial → Polynomial
  | [],       q       => q
  | a :: ps,  []      => a :: ps
  | a :: ps,  b :: qs => (a + b) :: add ps qs

/-- Evaluation is a homomorphism for `add`. -/
theorem eval_add (p q : Polynomial) (x : Nat) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil =>
      show eval q x = 0 + eval q x
      rw [Nat.zero_add]
  | cons a ps ih =>
      cases q with
      | nil =>
          show eval (a :: ps) x = eval (a :: ps) x + 0
          rw [Nat.add_zero]
      | cons b qs =>
          show (a + b) + x * eval (add ps qs) x
             = (a + x * eval ps x) + (b + x * eval qs x)
          rw [ih qs, Nat.mul_add]
          exact add_swap_middle a b (x * eval ps x) (x * eval qs x)

-- ============================================================================
-- Section 4: Scalar Multiplication and Multiplication
-- ============================================================================

/-- Multiply every coefficient by a scalar. -/
def scalarMul (c : Nat) : Polynomial → Polynomial
  | []        => []
  | a :: rest => (c * a) :: scalarMul c rest

theorem eval_scalarMul (c : Nat) (p : Polynomial) (x : Nat) :
    eval (scalarMul c p) x = c * eval p x := by
  induction p with
  | nil =>
      show 0 = c * 0
      rw [Nat.mul_zero]
  | cons a ps ih =>
      show (c * a) + x * eval (scalarMul c ps) x = c * (a + x * eval ps x)
      rw [ih, Nat.mul_add]
      -- (c*a) + x * (c * eval ps x) = c*a + c * (x * eval ps x)
      rw [show x * (c * eval ps x) = c * (x * eval ps x) by
            rw [← Nat.mul_assoc, Nat.mul_comm x c, Nat.mul_assoc]]

/-- Polynomial multiplication by convolution.
    `(a :: ps) * q = a·q + x·(ps · q)`, expressed as `add (scalarMul a q) (0 :: mul ps q)`. -/
def mul : Polynomial → Polynomial → Polynomial
  | [],      _ => []
  | a :: ps, q => add (scalarMul a q) (0 :: mul ps q)

/-- Evaluation is a homomorphism for `mul`. -/
theorem eval_mul (p q : Polynomial) (x : Nat) :
    eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil =>
      show 0 = 0 * eval q x
      rw [Nat.zero_mul]
  | cons a ps ih =>
      show eval (add (scalarMul a q) (0 :: mul ps q)) x
         = (a + x * eval ps x) * eval q x
      rw [eval_add, eval_scalarMul]
      -- a * eval q x + eval (0 :: mul ps q) x = (a + x * eval ps x) * eval q x
      show a * eval q x + (0 + x * eval (mul ps q) x)
         = (a + x * eval ps x) * eval q x
      rw [Nat.zero_add, ih, Nat.add_mul, ← Nat.mul_assoc]

-- ============================================================================
-- Section 5: Composition
--
-- `compose p q` denotes `p ∘ q`. Built by recursing on `p`:
--   `compose [] q     = []`     (zero ∘ q = zero)
--   `compose (a::ps) q = [a] + q · (compose ps q)`
-- ============================================================================

/-- Polynomial composition: `(compose p q)(x) = p(q(x))`. -/
def compose : Polynomial → Polynomial → Polynomial
  | [],      _ => []
  | a :: ps, q => add [a] (mul q (compose ps q))

/-- Evaluating a single-coefficient polynomial is just that coefficient. -/
private theorem eval_singleton (a x : Nat) : eval [a] x = a := by
  show a + x * 0 = a
  rw [Nat.mul_zero, Nat.add_zero]

/-- Evaluation is a homomorphism for `compose`. -/
theorem eval_compose (p q : Polynomial) (x : Nat) :
    eval (compose p q) x = eval p (eval q x) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
      show eval (add [a] (mul q (compose ps q))) x
         = a + eval q x * eval ps (eval q x)
      rw [eval_add, eval_singleton, eval_mul, ih]

-- ============================================================================
-- Section 6: Coefficient Access and Pointwise Domination
--
-- These lemmas are infrastructure for the *polynomial-fixed-point* /
-- *polynomial-self-domination* problem encountered in the Berry-diagonal
-- argument (`Meta.ReverseChaitin.kleene_polynomial_self_dominates`).
--
-- The Kleene construction produces a polynomial `kleene_q w p` whose
-- degree is bounded by a *UTM-model constant* (independent of `p`!), and
-- whose coefficients grow polynomially in `|p|`.  Picking `p =
-- replicate (D+1) N` with `N` large enough makes `p` dominate `q`
-- coefficient-wise, hence pointwise.  No polynomial fixed-point reasoning
-- is needed; the degree being a constant resolves the self-reference.
-- ============================================================================

/-- Coefficient at index `i` (zero if out of range). -/
def coef : Polynomial → Nat → Nat
  | [],       _     => 0
  | a :: _,   0     => a
  | _ :: rest, i + 1 => coef rest i

@[simp] theorem coef_nil (i : Nat) : coef [] i = 0 := by cases i <;> rfl

@[simp] theorem coef_cons_zero (a : Nat) (rest : Polynomial) :
    coef (a :: rest) 0 = a := rfl

@[simp] theorem coef_cons_succ (a : Nat) (rest : Polynomial) (i : Nat) :
    coef (a :: rest) (i + 1) = coef rest i := rfl

theorem coef_eq_zero_of_le_length (p : Polynomial) (i : Nat)
    (h : p.length ≤ i) : coef p i = 0 := by
  induction p generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp at h
    | succ j =>
      simp only [coef_cons_succ]
      apply ih
      simp at h
      omega

/-- All-zero coefficients ⇒ zero evaluation. -/
private theorem eval_zero_of_coef_zero {q : Polynomial}
    (h : ∀ i, coef q i = 0) (x : Nat) : eval q x = 0 := by
  induction q with
  | nil => rfl
  | cons a rest ih =>
    have ha : a = 0 := h 0
    have h_rest : ∀ i, coef rest i = 0 := fun i => h (i + 1)
    show a + x * eval rest x = 0
    rw [ha, ih h_rest]; simp

/-- **Pointwise domination → pointwise evaluation domination.**

    If every coefficient of `q` is dominated by the corresponding
    coefficient of `p`, then `eval q x ≤ eval p x` at every `x`.

    This is the bedrock fact behind the Kleene polynomial-fixed-point
    construction: rather than picking `p` to dominate `q` "at the right
    point," we pick `p` to dominate `q` coefficient-wise — a much
    stronger condition that is easy to arrange when `q`'s degree is
    bounded by a constant. -/
theorem eval_le_of_coef_le {p q : Polynomial}
    (h : ∀ i, coef q i ≤ coef p i) (x : Nat) :
    eval q x ≤ eval p x := by
  induction p generalizing q with
  | nil =>
    have h_zero_coef : ∀ i, coef q i = 0 := fun i => Nat.le_zero.mp (h i)
    have h_ev : eval q x = 0 := eval_zero_of_coef_zero h_zero_coef x
    show eval q x ≤ eval [] x
    simp [eval, h_ev]
  | cons a ps ih =>
    cases q with
    | nil =>
      show 0 ≤ a + x * eval ps x
      exact Nat.zero_le _
    | cons b qs =>
      have h_head : b ≤ a := by simpa using h 0
      have h_tail : ∀ i, coef qs i ≤ coef ps i := fun i => by
        have := h (i + 1); simpa using this
      have h_ev : eval qs x ≤ eval ps x := ih h_tail
      show b + x * eval qs x ≤ a + x * eval ps x
      exact Nat.add_le_add h_head (Nat.mul_le_mul_left x h_ev)

/-- **The flat polynomial** `replicate (D+1) N`: all coefficients equal `N`,
    degree `D`. The basic dominating polynomial. -/
def flat (D N : Nat) : Polynomial := List.replicate (D + 1) N

@[simp] theorem flat_length (D N : Nat) : (flat D N).length = D + 1 := by
  simp [flat]

theorem coef_replicate (n N i : Nat) :
    coef (List.replicate n N) i = if i < n then N else 0 := by
  induction n generalizing i with
  | zero => simp [List.replicate]
  | succ n ih =>
    cases i with
    | zero => simp [List.replicate]
    | succ j =>
      show coef (N :: List.replicate n N) (j + 1) = if j + 1 < n + 1 then N else 0
      rw [coef_cons_succ, ih j]
      by_cases h : j < n
      · simp [h, Nat.succ_lt_succ h]
      · have hn : ¬ j + 1 < n + 1 := fun h' => h (Nat.lt_of_succ_lt_succ h')
        simp [h, hn]

theorem coef_flat (D N i : Nat) :
    coef (flat D N) i = if i ≤ D then N else 0 := by
  unfold flat
  rw [coef_replicate]
  by_cases h : i ≤ D
  · have h' : i < D + 1 := Nat.lt_succ_of_le h
    simp [h, h']
  · have h' : ¬ i < D + 1 := fun hlt => h (Nat.lt_succ_iff.mp hlt)
    simp [h, h']

/-- **Domination by the flat polynomial.**

    If `q.length ≤ D + 1` and every coefficient of `q` is at most `N`,
    then `flat D N` dominates `q` pointwise.

    This is the constructive resolution of the polynomial-domination
    fixed point: when the degree of `q` is a *constant* `D` (UTM-model
    constant, independent of `p`!), choose `p := flat D N` with `N` large
    enough.  The coefficient-wise bound `N ≥ coef q i` is concrete and
    discharges directly. -/
theorem eval_le_flat {q : Polynomial} {D N : Nat}
    (h_len : q.length ≤ D + 1)
    (h_coef : ∀ i, coef q i ≤ N) (x : Nat) :
    eval q x ≤ eval (flat D N) x :=
  eval_le_of_coef_le (fun i => by
    by_cases hi : i ≤ D
    · rw [coef_flat]; simp [hi]; exact h_coef i
    · have hi' : D + 1 ≤ i := Nat.lt_of_not_le hi
      have hq : q.length ≤ i := Nat.le_trans h_len hi'
      rw [coef_eq_zero_of_le_length q i hq]
      exact Nat.zero_le _) x

/-- **Every polynomial has a coefficient upper bound.** Since `Polynomial`
    is a finite list and `coef` returns `0` past the end, the max of the
    head and the IH bound dominates all coefficients. -/
theorem exists_coef_bound :
    ∀ (p : Polynomial), ∃ N : Nat, ∀ i, coef p i ≤ N
  | [] => ⟨0, fun i => by rw [coef_nil]; exact Nat.le_refl _⟩
  | a :: rest => by
      obtain ⟨N, hN⟩ := exists_coef_bound rest
      refine ⟨max a N, ?_⟩
      intro i
      cases i with
      | zero =>
        show a ≤ max a N
        exact Nat.le_max_left _ _
      | succ j =>
        show coef rest j ≤ max a N
        exact Nat.le_trans (hN j) (Nat.le_max_right _ _)

-- ============================================================================
-- Section 7: Structural Length and Coefficient Bounds
--
-- Layer-B infrastructure: these lemmas let downstream code extract a
-- `length ≤ D + 1` and `∀ i, coef ≤ N` witness from a polynomial built
-- up by `add`, `mul`, `compose`, and `scalarMul`. Used in
-- `Meta/ReverseChaitin` to discharge `kleene_q_raw_admits_dominating_flat`
-- from the structured `compose/add` form of `kleene_q_raw`.
-- ============================================================================

theorem scalarMul_length (c : Nat) :
    ∀ (p : Polynomial), (scalarMul c p).length = p.length
  | []      => rfl
  | _ :: ps => by
      show (scalarMul c (_ :: ps)).length = ps.length + 1
      show (_ :: scalarMul c ps).length = ps.length + 1
      rw [List.length_cons, scalarMul_length c ps]

theorem coef_scalarMul (c : Nat) :
    ∀ (p : Polynomial) (i : Nat), coef (scalarMul c p) i = c * coef p i
  | [],      _     => by show 0 = c * 0; rw [Nat.mul_zero]
  | _ :: _,  0     => rfl
  | _ :: ps, i + 1 => by
      show coef (scalarMul c ps) i = c * coef ps i
      exact coef_scalarMul c ps i

/-- **Length of `add`.** Exactly the max of the two operand lengths. -/
theorem add_length :
    ∀ (p q : Polynomial), (add p q).length = max p.length q.length
  | [],      q       => by
      show q.length = max 0 q.length
      omega
  | _ :: _,  []      => by
      show (_ :: _).length = max (_ :: _).length 0
      omega
  | _ :: ps, _ :: qs => by
      show (add ps qs).length + 1 = max (ps.length + 1) (qs.length + 1)
      rw [add_length ps qs]
      omega

/-- **Coefficient of `add`.** Coefficient-wise sum. -/
theorem coef_add :
    ∀ (p q : Polynomial) (i : Nat),
      coef (add p q) i = coef p i + coef q i
  | [],       q,       i     => by
      show coef q i = coef [] i + coef q i
      rw [coef_nil, Nat.zero_add]
  | _ :: _,   [],      i     => by
      show coef (_ :: _) i = coef (_ :: _) i + coef [] i
      rw [coef_nil, Nat.add_zero]
  | _ :: _,   _ :: _,  0     => rfl
  | _ :: ps,  _ :: qs, i + 1 => by
      show coef (add ps qs) i = coef ps i + coef qs i
      exact coef_add ps qs i

/-- **Length of `mul`.** Bounded by sum of operand lengths. -/
theorem mul_length :
    ∀ (p q : Polynomial), (mul p q).length ≤ p.length + q.length
  | [],      _ => by show 0 ≤ _; exact Nat.zero_le _
  | _ :: ps, q => by
      show (add (scalarMul _ q) (0 :: mul ps q)).length ≤ ps.length + 1 + q.length
      rw [add_length, scalarMul_length]
      show max q.length ((mul ps q).length + 1) ≤ ps.length + 1 + q.length
      have h_ih : (mul ps q).length ≤ ps.length + q.length := mul_length ps q
      omega

/-- **Length of `compose`.** Bounded by `p.length * q.length + 1`.

    Not tight w.r.t. the abstract degree (composition's actual degree
    is `(p.length-1)*(q.length-1)` when there are no trailing zeros),
    but tight enough for our use: `kleene_q_raw`'s `compose` chain has
    `p.length` and `q.length` bounded by small UTM constants. -/
theorem compose_length :
    ∀ (p q : Polynomial), (compose p q).length ≤ p.length * q.length + 1
  | [],      _ => by show 0 ≤ _; exact Nat.zero_le _
  | a :: ps, q => by
      show (add [a] (mul q (compose ps q))).length ≤ (ps.length + 1) * q.length + 1
      rw [add_length]
      have h_ih : (compose ps q).length ≤ ps.length * q.length + 1 :=
        compose_length ps q
      have h_mul : (mul q (compose ps q)).length ≤ q.length + (compose ps q).length :=
        mul_length q (compose ps q)
      have h_one : ([a] : Polynomial).length = 1 := rfl
      rw [h_one]
      have h_step : (mul q (compose ps q)).length ≤ q.length + (ps.length * q.length + 1) :=
        Nat.le_trans h_mul (Nat.add_le_add_left h_ih _)
      have h_expand : (ps.length + 1) * q.length + 1 = q.length + (ps.length * q.length + 1) := by
        show (ps.length + 1) * q.length + 1 = q.length + ps.length * q.length + 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (ps.length * q.length) q.length]
      rw [h_expand]
      omega

/-- **Coefficient formula for a length-2 polynomial.** -/
theorem coef_pair_short (a b : Nat) :
    ∀ i, coef [a, b] i = (if i = 0 then a else if i = 1 then b else 0)
  | 0     => rfl
  | 1     => rfl
  | n + 2 => by
      show coef ([] : Polynomial) n = (if n + 2 = 0 then a else if n + 2 = 1 then b else 0)
      have h1 : ¬ (n + 2 = 0) := Nat.succ_ne_zero _
      have h2 : ¬ (n + 2 = 1) := by omega
      rw [coef_nil, if_neg h1, if_neg h2]

/-- **Uniform coefficient bound on a length-2 polynomial.** Every
    coefficient of `[a, b]` is bounded by any `N` that dominates both `a`
    and `b`. Used to bound polynomial pair-tails in `Meta/ReverseChaitin`. -/
theorem coef_pair_le {a b N : Nat} (ha : a ≤ N) (hb : b ≤ N) :
    ∀ i, coef [a, b] i ≤ N
  | 0     => ha
  | 1     => hb
  | n + 2 => by
      show coef ([] : Polynomial) n ≤ N
      rw [coef_nil]
      exact Nat.zero_le _

/-- **Coefficient bound for `mul`.**

    Every coefficient of `mul p q` is at most `Np * Nq * p.length`,
    where `Np`, `Nq` are uniform bounds on `p`'s and `q`'s coefficients.
    The factor `p.length` reflects the worst-case convolution length. -/
theorem coef_mul_bound :
    ∀ (p q : Polynomial) {Np Nq : Nat},
      (∀ i, coef p i ≤ Np) → (∀ i, coef q i ≤ Nq) →
      ∀ i, coef (mul p q) i ≤ Np * Nq * p.length
  | [],      _, _, _, _, _, _ => by
      show coef (mul [] _) _ ≤ _
      rw [show mul [] _ = [] from rfl, coef_nil]
      exact Nat.zero_le _
  | a :: ps, q, Np, Nq, hp, hq, i => by
      show coef (add (scalarMul a q) (0 :: mul ps q)) i ≤ Np * Nq * (ps.length + 1)
      rw [coef_add, coef_scalarMul]
      have h_a : a ≤ Np := hp 0
      have h_q : coef q i ≤ Nq := hq i
      have h_sm : a * coef q i ≤ Np * Nq := Nat.mul_le_mul h_a h_q
      have hp' : ∀ k, coef ps k ≤ Np := fun k => hp (k + 1)
      cases i with
      | zero =>
        show a * coef q 0 + coef (0 :: mul ps q) 0 ≤ Np * Nq * (ps.length + 1)
        show a * coef q 0 + 0 ≤ Np * Nq * (ps.length + 1)
        rw [Nat.add_zero]
        have : Np * Nq ≤ Np * Nq * (ps.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        exact Nat.le_trans h_sm this
      | succ j =>
        show a * coef q (j+1) + coef (0 :: mul ps q) (j+1) ≤ Np * Nq * (ps.length + 1)
        show a * coef q (j+1) + coef (mul ps q) j ≤ Np * Nq * (ps.length + 1)
        have h_ih : coef (mul ps q) j ≤ Np * Nq * ps.length :=
          coef_mul_bound ps q hp' hq j
        have h_total : a * coef q (j+1) + coef (mul ps q) j ≤ Np * Nq + Np * Nq * ps.length :=
          Nat.add_le_add h_sm h_ih
        have h_eq : Np * Nq * (ps.length + 1) = Np * Nq + Np * Nq * ps.length := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        rw [h_eq]
        exact h_total

/-- **Coefficient bound for `compose`.**

    Every coefficient of `compose p q` is bounded by
    `Np * (Nq * q.length + 1) ^ p.length`. Exponential in `p.length`,
    but `p.length` is a UTM-model constant in the Kleene application. -/
theorem coef_compose_bound :
    ∀ (p q : Polynomial) {Np Nq : Nat},
      (∀ i, coef p i ≤ Np) → (∀ i, coef q i ≤ Nq) →
      ∀ i, coef (compose p q) i ≤ Np * (Nq * q.length + 1) ^ p.length
  | [],      _, _, _, _, _, _ => by
      show coef (compose [] _) _ ≤ _
      rw [show compose [] _ = [] from rfl, coef_nil]
      exact Nat.zero_le _
  | a :: ps, q, Np, Nq, hp, hq, i => by
      show coef (add [a] (mul q (compose ps q))) i ≤
           Np * (Nq * q.length + 1) ^ (ps.length + 1)
      rw [coef_add]
      have hp' : ∀ k, coef ps k ≤ Np := fun k => hp (k + 1)
      have h_lead : coef [a] i ≤ Np := by
        cases i with
        | zero => exact hp 0
        | succ j =>
          show coef ([] : Polynomial) j ≤ Np
          rw [coef_nil]; exact Nat.zero_le _
      have h_ih : ∀ k, coef (compose ps q) k ≤ Np * (Nq * q.length + 1) ^ ps.length :=
        fun k => coef_compose_bound ps q hp' hq k
      have h_mul := coef_mul_bound q (compose ps q) hq h_ih i
      -- Abbreviation: B := Np * (Nq * q.length + 1) ^ ps.length.
      have one_le_pow : (1 : Nat) ≤ (Nq * q.length + 1) ^ ps.length :=
        Nat.one_le_pow ps.length _ (Nat.succ_pos _)
      have h_np : Np ≤ Np * (Nq * q.length + 1) ^ ps.length :=
        Nat.le_mul_of_pos_right Np one_le_pow
      -- Rearrange h_mul into the form B * (Nq * q.length).
      have h_rearrange :
          Nq * (Np * (Nq * q.length + 1) ^ ps.length) * q.length
          = Np * (Nq * q.length + 1) ^ ps.length * (Nq * q.length) := by
        rw [Nat.mul_comm Nq (Np * (Nq * q.length + 1) ^ ps.length), Nat.mul_assoc]
      have h_mul' : coef (mul q (compose ps q)) i
                  ≤ Np * (Nq * q.length + 1) ^ ps.length * (Nq * q.length) := by
        rw [← h_rearrange]; exact h_mul
      -- Rewrite the RHS: Np * (M+1)^(ps.length+1) = B * (M+1) = B * M + B.
      have target_eq : Np * (Nq * q.length + 1) ^ (ps.length + 1)
                     = Np * (Nq * q.length + 1) ^ ps.length * (Nq * q.length)
                       + Np * (Nq * q.length + 1) ^ ps.length := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      rw [target_eq]
      have h_lead' : coef [a] i ≤ Np * (Nq * q.length + 1) ^ ps.length :=
        Nat.le_trans h_lead h_np
      have h_add :
          coef [a] i + coef (mul q (compose ps q)) i
          ≤ Np * (Nq * q.length + 1) ^ ps.length
            + Np * (Nq * q.length + 1) ^ ps.length * (Nq * q.length) :=
        Nat.add_le_add h_lead' h_mul'
      have h_comm :
          Np * (Nq * q.length + 1) ^ ps.length
            + Np * (Nq * q.length + 1) ^ ps.length * (Nq * q.length)
          = Np * (Nq * q.length + 1) ^ ps.length * (Nq * q.length)
            + Np * (Nq * q.length + 1) ^ ps.length :=
        Nat.add_comm _ _
      rw [← h_comm]; exact h_add

-- ============================================================================
-- Section 8: Polynomial domination of Nat→Nat functions
--
-- `PolyDom f` := some polynomial pointwise-dominates `f`. Closed under the
-- operations that arise in step-count bounds (constants, identity, `+`, `*`,
-- precomposition with `n ↦ n+1`, monotone ≤). This lets a step bound assembled
-- from `+`/`*`/recursion be packaged as `eval pM` without expanding monomials
-- (which `omega` cannot, there being no nonlinear arithmetic / Mathlib here).
-- ============================================================================

/-- `f` is pointwise dominated by some polynomial. -/
def PolyDom (f : Nat → Nat) : Prop := ∃ p : Polynomial, ∀ n, f n ≤ eval p n

theorem polyDom_const (c : Nat) : PolyDom (fun _ => c) :=
  ⟨[c], fun n => by show c ≤ c + n * 0; rw [Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _⟩

theorem polyDom_id : PolyDom (fun n => n) :=
  ⟨[0, 1], fun n => by
    show n ≤ 0 + n * (1 + n * 0)
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]; exact Nat.le_refl _⟩

/-- Domination is preserved by pointwise `≤`. -/
theorem polyDom_of_le {f g : Nat → Nat} (h : ∀ n, f n ≤ g n) (hg : PolyDom g) :
    PolyDom f := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, fun n => Nat.le_trans (h n) (hp n)⟩

theorem polyDom_add {f g : Nat → Nat} (hf : PolyDom f) (hg : PolyDom g) :
    PolyDom (fun n => f n + g n) := by
  obtain ⟨pf, hpf⟩ := hf
  obtain ⟨pg, hpg⟩ := hg
  exact ⟨add pf pg, fun n => by rw [eval_add]; exact Nat.add_le_add (hpf n) (hpg n)⟩

theorem polyDom_mul {f g : Nat → Nat} (hf : PolyDom f) (hg : PolyDom g) :
    PolyDom (fun n => f n * g n) := by
  obtain ⟨pf, hpf⟩ := hf
  obtain ⟨pg, hpg⟩ := hg
  exact ⟨mul pf pg, fun n => by rw [eval_mul]; exact Nat.mul_le_mul (hpf n) (hpg n)⟩

/-- Precomposition with `n ↦ n + 1` preserves domination (compose with `[1,1]`). -/
theorem polyDom_shift {f : Nat → Nat} (hf : PolyDom (fun n => f n)) :
    PolyDom (fun n => f (n + 1)) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨compose p [1, 1], fun n => ?_⟩
  have hev : eval [1, 1] n = n + 1 := by
    show 1 + n * (1 + n * 0) = n + 1
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; omega
  rw [eval_compose, hev]; exact hp (n + 1)

/-- A polynomial evaluated at `n` is itself `PolyDom` (as a function of `n`). -/
theorem polyDom_eval (p : Polynomial) : PolyDom (fun n => eval p n) :=
  ⟨p, fun _ => Nat.le_refl _⟩

/-- **`eval` is monotone** in the evaluation point (all coefficients are `≥ 0`). -/
theorem eval_mono (p : Polynomial) {m n : Nat} (h : m ≤ n) : eval p m ≤ eval p n := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a ps ih =>
      show a + m * eval ps m ≤ a + n * eval ps n
      exact Nat.add_le_add_left (Nat.mul_le_mul h ih) a

/-- Precomposition with any `g` satisfying `g n ≤ n` preserves domination (uses `eval_mono`). -/
theorem polyDom_comp_le {f g : Nat → Nat} (hg : ∀ n, g n ≤ n) (hf : PolyDom f) :
    PolyDom (fun n => f (g n)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun n => Nat.le_trans (hp (g n)) (eval_mono p (hg n))⟩

/-- Precomposition with the predecessor `n ↦ n - 1` preserves domination. -/
theorem polyDom_pred {f : Nat → Nat} (hf : PolyDom f) : PolyDom (fun n => f (n - 1)) :=
  polyDom_comp_le (fun n => Nat.sub_le n 1) hf

end Polynomial

end PNP.Complexity
