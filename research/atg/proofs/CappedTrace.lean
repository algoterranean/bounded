import Std

namespace ATG.CappedTrace

/-- Actual recurrence, not an a priori definition by large powers. -/
def capPow (a M : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => min M (a * capPow a M i)

theorem min_mul_min (a M x : Nat) :
    min M (a * min M x) = min M (a*x) := by
  by_cases hx : x ≤ M
  · rw [Nat.min_eq_right hx]
  · have hx' : M ≤ x := by omega
    rw [Nat.min_eq_left hx']
    cases a with
    | zero => simp
    | succ a =>
      have ha : 1 ≤ a+1 := by omega
      have hm : M ≤ (a+1)*M := by
        simpa using Nat.mul_le_mul_right M ha
      have hn : M ≤ (a+1)*x :=
        Nat.le_trans hm (Nat.mul_le_mul_left (a+1) hx')
      rw [Nat.min_eq_left hm, Nat.min_eq_left hn]

theorem capPow_exact (a M : Nat) (hM : 1 ≤ M) :
    ∀ d, capPow a M d = min M (a^d) := by
  intro d
  induction d with
  | zero => simp [capPow, Nat.min_eq_right hM]
  | succ d ih =>
    rw [capPow, ih, min_mul_min, Nat.pow_succ, Nat.mul_comm a]

theorem capPow_bounded (a M d : Nat) (hM : 1 ≤ M) :
    capPow a M d ≤ M := by
  rw [capPow_exact a M hM]
  exact Nat.min_le_left _ _

/-- Finite supplied certificate of d+1 rows, each a bounded value ≤ M.
The recurrence is checked locally at every adjacent pair. -/
structure Certificate (a M d : Nat) where
  row : Fin (d+1) → Fin (M+1)
  start : (row ⟨0, by omega⟩).val = 1
  step : ∀ i : Nat, (hi : i<d) →
    (row ⟨i+1, by omega⟩).val = min M (a * (row ⟨i, by omega⟩).val)

def endpoint {a M d : Nat} (c : Certificate a M d) : Nat :=
  (c.row ⟨d, by omega⟩).val

/-- Construct the bounded sequence using only the saturated recurrence. -/
def makeCertificate (a M d : Nat) (hM : 1 ≤ M) : Certificate a M d where
  row i := ⟨capPow a M i.val, by
    have h := capPow_bounded a M i.val hM
    omega⟩
  start := rfl
  step i _ := rfl

/-- Every supplied local certificate agrees row by row with the
canonical recurrence. No computation-existence assumption here. -/
theorem certificate_rows {a M d : Nat} (c : Certificate a M d) :
    ∀ i : Nat, (hi : i≤d) → (c.row ⟨i, by omega⟩).val = capPow a M i := by
  intro i
  induction i with
  | zero => intro hi; exact c.start
  | succ i ih =>
    intro hi
    rw [c.step i (by omega), ih (by omega)]
    rfl

theorem certificate_exact {a M d : Nat} (c : Certificate a M d) (hM : 1≤M) :
    endpoint c = min M (a^d) := by
  rw [endpoint, certificate_rows c d (by omega), capPow_exact a M hM]

/-- Interpret each bounded value as the one-hot row in a supplied
bit-table with d+1 by M+1 cells. -/
def hot {a M d : Nat} (c : Certificate a M d)
    (i : Fin (d+1)) (j : Fin (M+1)) : Bool := decide (c.row i = j)

theorem hot_unique {a M d : Nat} (c : Certificate a M d) (i : Fin (d+1)) :
    ∃ j, hot c i j = true ∧ ∀ k, hot c i k = true → j=k := by
  refine ⟨c.row i, by simp [hot], ?_⟩
  intro k hk
  simpa [hot] using hk

/-- The selected clock M=(n+2)^2 is nonzero and every d=2
certificate at that cap has exactly the original quadratic endpoint. -/
theorem quadratic_endpoint (n : Nat)
    (c : Certificate (n+2) ((n+2)^2) 2) :
    endpoint c = (n+2)^2 := by
  have hm : 0 < (n+2)^2 := Nat.pow_pos (by omega)
  rw [certificate_exact c (by omega), Nat.min_self]

/-- Direct two-update proof, avoiding any use of full exponentiation
or general recurrence totality. This is the weak-base intended d=2 step. -/
theorem quadratic_local (n : Nat)
    (c : Certificate (n+2) ((n+2)*(n+2)) 2) :
    endpoint c = (n+2)*(n+2) := by
  have hdom : n+2 ≤ (n+2)*(n+2) := by
    have h := Nat.mul_le_mul_left (n+2) (show 1≤n+2 by omega)
    simpa using h
  have h0 := c.start
  have h1 := c.step 0 (by decide)
  rw [h0, Nat.mul_one, Nat.min_eq_right hdom] at h1
  have h2 := c.step 1 (by decide)
  rw [h1, Nat.min_self] at h2
  exact h2

/-- Finite chronological supplied configuration trace. The configuration
type may include output, state, heads, and tape contents; transition
must in particular freeze the full successful halted configuration. -/
structure Trace {C : Type} (initial : C) (next : C → C) (t : Nat) where
  row : Fin (t+1) → C
  start : row ⟨0, by omega⟩ = initial
  step : ∀ i : Nat, (hi : i<t) →
    row ⟨i+1, by omega⟩ = next (row ⟨i, by omega⟩)

def final {C : Type} {initial : C} {next : C→C} {t : Nat}
    (tr : Trace initial next t) : C := tr.row ⟨t, by omega⟩

/-- Restrict the actual finite table, preserving every local transition.
No missing run is computed. -/
def truncate {C : Type} {initial : C} {next : C→C} {t u : Nat}
    (tr : Trace initial next t) (hu : u≤t) : Trace initial next u where
  row i := tr.row ⟨i.val, by have h := i.isLt; omega⟩
  start := tr.start
  step i hi := tr.step i (by omega)

/-- Freeze the complete successful state through every later supplied row.
This includes the transition immediately after the accepting update. -/
theorem frozen_to {C : Type} {initial : C} {next : C→C} {t : Nat}
    (tr : Trace initial next t) (success : C→Prop)
    (freeze : ∀ c, success c → next c = c)
    (i : Nat) (hi : i≤t) (ok : success (tr.row ⟨i, by omega⟩)) :
    ∀ j : Nat, (hij : i≤j) → (hj : j≤t) →
      tr.row ⟨j, by omega⟩ = tr.row ⟨i, by omega⟩ := by
  intro j
  induction j with
  | zero =>
    intro hij hj
    have he : i=0 := by omega
    subst i
    rfl
  | succ j ih =>
    intro hij hj
    by_cases he : i=j+1
    · subst i
      rfl
    · have hprev := ih (by omega) (by omega)
      rw [tr.step j (by omega), hprev, freeze _ ok]

theorem success_monotone {C : Type} {initial : C} {next : C→C} {t u : Nat}
    (tr : Trace initial next t) (hu : u≤t) (success : C→Prop)
    (freeze : ∀ c, success c → next c = c)
    (ok : success (final (truncate tr hu))) :
    success (final tr) := by
  change success (tr.row ⟨u, by omega⟩) at ok
  change success (tr.row ⟨t, by omega⟩)
  rw [frozen_to tr success freeze u hu ok t hu (by omega)]
  exact ok

theorem failure_truncates {C : Type} {initial : C} {next : C→C} {t u : Nat}
    (tr : Trace initial next t) (hu : u≤t) (success : C→Prop)
    (freeze : ∀ c, success c → next c = c)
    (bad : ¬ success (final tr)) :
    ¬ success (final (truncate tr hu)) :=
  fun ok => bad (success_monotone tr hu success freeze ok)

/-- For a fixed input and exponent, a supplied full-clock failed trace
gives every cap's failed trace by truncation. Conversely the universal
cap statement gives the full-clock trace by choosing M=a^d;
this converse needs positivity of that supplied cap. -/
theorem all_caps_iff_full {C : Type} (initial : C) (next : C→C)
    (success : C→Prop) (freeze : ∀ c, success c → next c = c)
    (a d : Nat) (ha : 0<a) :
    (∀ M, 1≤M → ∃ cert : Certificate a M d,
      ∃ tr : Trace initial next (endpoint cert), ¬success (final tr)) ↔
    (∃ tr : Trace initial next (a^d), ¬success (final tr)) := by
  constructor
  · intro caps
    have hM : 1≤a^d := by have h := Nat.pow_pos (n := d) ha; omega
    obtain ⟨cert, tr, hb⟩ := caps (a^d) hM
    have he : endpoint cert = a^d := by
      rw [certificate_exact cert hM, Nat.min_self]
    have hle : a^d ≤ endpoint cert := by omega
    exact ⟨truncate tr hle, failure_truncates tr hle success freeze hb⟩
  · rintro ⟨tr,hbad⟩ M hM
    let cert := makeCertificate a M d hM
    have hu : endpoint cert ≤ a^d := by
      rw [certificate_exact cert hM]
      exact Nat.min_le_right _ _
    exact ⟨cert,truncate tr hu,failure_truncates tr hu success freeze hbad⟩

end ATG.CappedTrace
#print axioms ATG.CappedTrace.quadratic_local
#print axioms ATG.CappedTrace.quadratic_endpoint
#print axioms ATG.CappedTrace.failure_truncates
#print axioms ATG.CappedTrace.all_caps_iff_full
