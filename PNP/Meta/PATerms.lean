/-! Arithmetic terms and elementary term facts shared by the first-order
research development and the historical HOAS layer. No provability assumptions
or formula interpretation are imported here. Original declaration names and
bodies are retained. -/

namespace PNP.Meta.PA

/-- Arithmetic terms in the language of PA. Variables are indexed by `Nat`. -/
inductive PATerm : Type where
  /-- A variable `x_n`. -/
  | var  : Nat → PATerm
  /-- The constant `0`. -/
  | zero : PATerm
  /-- The successor operation `S(t)`. -/
  | succ : PATerm → PATerm
  /-- Addition `t₁ + t₂`. -/
  | add  : PATerm → PATerm → PATerm
  /-- Multiplication `t₁ · t₂`. -/
  | mul  : PATerm → PATerm → PATerm
  deriving Repr, DecidableEq

namespace PATerm

/-- The numeral `n` as a `PATerm`, i.e., `S^n(0)`. -/
def numeral : Nat → PATerm
  | 0     => zero
  | n + 1 => succ (numeral n)

end PATerm

/-- Substitute `t` for `var n` in a PA term. -/
def PATerm.subst : PATerm → Nat → PATerm → PATerm
  | .var k,     n, t => if k = n then t else .var k
  | .zero,      _, _ => .zero
  | .succ s,    n, t => .succ (s.subst n t)
  | .add s u,   n, t => .add (s.subst n t) (u.subst n t)
  | .mul s u,   n, t => .mul (s.subst n t) (u.subst n t)

/-- Substituting `var n` by `t` in `var n` itself yields `t`. -/
@[simp] theorem PATerm.subst_var_self (n : Nat) (t : PATerm) :
    (PATerm.var n).subst n t = t := by
  show (if n = n then t else .var n) = t
  simp

/-- `NotIn n t`: the variable `var n` does not occur in `t`. -/
def PATerm.NotIn : Nat → PATerm → Prop
  | n, .var k      => k ≠ n
  | _, .zero       => True
  | n, .succ t     => NotIn n t
  | n, .add t₁ t₂  => NotIn n t₁ ∧ NotIn n t₂
  | n, .mul t₁ t₂  => NotIn n t₁ ∧ NotIn n t₂

/-- If `var n` doesn't occur in `s`, substituting for it is a no-op. -/
theorem PATerm.subst_of_notIn (n : Nat) (t : PATerm) :
    ∀ s, PATerm.NotIn n s → s.subst n t = s := by
  intro s h
  induction s with
  | var k =>
    have hne : k ≠ n := h
    show (if k = n then t else .var k) = .var k
    rw [if_neg hne]
  | zero => rfl
  | succ s' ih =>
    show PATerm.succ (s'.subst n t) = PATerm.succ s'
    rw [ih h]
  | add s₁ s₂ ih₁ ih₂ =>
    show PATerm.add (s₁.subst n t) (s₂.subst n t) = PATerm.add s₁ s₂
    obtain ⟨h₁, h₂⟩ := h
    rw [ih₁ h₁, ih₂ h₂]
  | mul s₁ s₂ ih₁ ih₂ =>
    show PATerm.mul (s₁.subst n t) (s₂.subst n t) = PATerm.mul s₁ s₂
    obtain ⟨h₁, h₂⟩ := h
    rw [ih₁ h₁, ih₂ h₂]

/-- Evaluate a PA term as a Nat under the identity assignment
    (`var n ↦ n`). -/
def PATerm.eval : PATerm → Nat
  | .var n      => n
  | .zero       => 0
  | .succ t     => t.eval + 1
  | .add t₁ t₂  => t₁.eval + t₂.eval
  | .mul t₁ t₂  => t₁.eval * t₂.eval

/-- A term with no variables. -/
def PATerm.Closed : PATerm → Prop
  | .var _ => False
  | .zero => True
  | .succ t => PATerm.Closed t
  | .add s t => PATerm.Closed s ∧ PATerm.Closed t
  | .mul s t => PATerm.Closed s ∧ PATerm.Closed t

theorem closed_notIn : ∀ (t : PATerm), t.Closed → ∀ n, PATerm.NotIn n t
  | .var _, h, _ => h.elim
  | .zero, _, _ => trivial
  | .succ t, h, n => closed_notIn t h n
  | .add s t, h, n => ⟨closed_notIn s h.1 n, closed_notIn t h.2 n⟩
  | .mul s t, h, n => ⟨closed_notIn s h.1 n, closed_notIn t h.2 n⟩

theorem numeral_closed : ∀ n, (PATerm.numeral n).Closed
  | 0 => trivial
  | n + 1 => numeral_closed n

theorem closed_add {s t : PATerm} (hs : s.Closed) (ht : t.Closed) :
    (PATerm.add s t).Closed := ⟨hs, ht⟩

theorem closed_mul {s t : PATerm} (hs : s.Closed) (ht : t.Closed) :
    (PATerm.mul s t).Closed := ⟨hs, ht⟩

/-- Substitution is the identity on closed terms. -/
theorem subst_closed (t : PATerm) (h : t.Closed) (n : Nat) (u : PATerm) :
    t.subst n u = t :=
  PATerm.subst_of_notIn n u t (closed_notIn t h n)

/-- Variable substitution at a different index is the identity. -/
theorem subst_var_ne {m n : Nat} (h : m ≠ n) (t : PATerm) :
    (PATerm.var m).subst n t = .var m := by
  show (if m = n then t else .var m) = .var m
  rw [if_neg h]

/-- **`PATerm.numeral n` evaluates to `n`.** -/
theorem PATerm.numeral_eval : ∀ (n : Nat), (PATerm.numeral n).eval = n
  | 0 => rfl
  | n + 1 => by
      show (PATerm.numeral n).eval + 1 = n + 1
      rw [PATerm.numeral_eval n]

/-- **PA-level addition of numerals evaluates to Nat addition.** -/
theorem PATerm.numeral_add_eval (m n : Nat) :
    (PATerm.add (.numeral m) (.numeral n)).eval = m + n := by
  show (PATerm.numeral m).eval + (PATerm.numeral n).eval = m + n
  rw [PATerm.numeral_eval, PATerm.numeral_eval]

/-- **PA-level multiplication of numerals evaluates to Nat multiplication.** -/
theorem PATerm.numeral_mul_eval (m n : Nat) :
    (PATerm.mul (.numeral m) (.numeral n)).eval = m * n := by
  show (PATerm.numeral m).eval * (PATerm.numeral n).eval = m * n
  rw [PATerm.numeral_eval, PATerm.numeral_eval]

end PNP.Meta.PA
