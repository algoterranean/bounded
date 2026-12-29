import L2166Base

namespace L2166Object
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof

-- All proofs here use the historical actual Derives constructors, not a
-- semantic truth rule. A branch proof can discharge an original guard
-- after substituting any selected reply term.
theorem guard_skip {n : Nat} {Γ : List (Form n)} {C Q R : Form n}
    (h : Derives Γ (.not (.and (.imp C Q) R)))
    (hn : Derives Γ (.not C)) : Derives Γ (.not R) := by
  apply Derives.notI
  have h' : Derives (R::Γ) (.not (.and (.imp C Q) R)) :=
    Derives.weak (by intro x hx; simp [hx]) h
  have hn' : Derives (C::R::Γ) (.not C) :=
    Derives.weak (by intro x hx; simp [hx]) hn
  have hc : Derives (C::R::Γ) C := Derives.hyp (by simp)
  have imp : Derives (R::Γ) (.imp C Q) :=
    Derives.impI (Derives.falseE (Derives.notE hn' hc))
  exact Derives.notE h' (Derives.andI imp (Derives.hyp (by simp)))

-- Substitution of a dummy reply, or actual earlier reply term, inside
-- EVERY later formula and context, before discharging the skipped guard.
theorem guard_skip_subst {n m : Nat} {Γ : List (Form n)} {C Q R : Form n}
    (s : Sub n m) (h : Derives Γ (.not (.and (.imp C Q) R)))
    (hn : Derives (Γ.map (subst s)) (.not (subst s C))) :
    Derives (Γ.map (subst s)) (.not (subst s R)) := by
  have hh := Derives.sub s h
  exact guard_skip hh hn

-- On a canonical branch drop the guarded presentation: since Q implies
-- C→Q, an all-passing original Q path contradicts guarded refutation.
theorem canonical_active {n : Nat} {Γ : List (Form n)} {C Q R : Form n}
    (h : Derives Γ (.not (.and (.imp C Q) R))) :
    Derives Γ (.not (.and Q R)) := by
  apply Derives.notI
  have h' : Derives ((.and Q R)::Γ) (.not (.and (.imp C Q) R)) :=
    Derives.weak (by intro x hx; simp [hx]) h
  have pair : Derives ((.and Q R)::Γ) (.and Q R) := Derives.hyp (by simp)
  have hq := Derives.andL pair
  have hr := Derives.andR pair
  have imp : Derives ((.and Q R)::Γ) (.imp C Q) :=
    Derives.impI (Derives.weak (by intro x hx; simp [hx]) hq)
  exact Derives.notE h' (Derives.andI imp hr)

-- Safe response caches and actual supplied reuse implications can
-- discharge a known Q (or any already verified passing formula).
theorem proved_skip {n : Nat} {Γ : List (Form n)} {P R : Form n}
    (h : Derives Γ (.not (.and P R))) (hp : Derives Γ P) :
    Derives Γ (.not R) := by
  apply Derives.notI
  have h' : Derives (R::Γ) (.not (.and P R)) := Derives.weak (by intro x hx; simp [hx]) h
  have hp' : Derives (R::Γ) P := Derives.weak (by intro x hx; simp [hx]) hp
  exact Derives.notE h' (Derives.andI hp' (Derives.hyp (by simp)))

theorem proved_skip_subst {n m : Nat} {Γ : List (Form n)} {P R : Form n}
    (s : Sub n m) (h : Derives Γ (.not (.and P R)))
    (hp : Derives (Γ.map (subst s)) (subst s P)) :
    Derives (Γ.map (subst s)) (.not (subst s R)) := by
  exact proved_skip (Derives.sub s h) hp

-- Contract a list of proven passing tests. Exact source disjunction can
-- be represented as negation of a conjunction; this removes an entire
-- discharged prefix after simultaneous term substitution.
def chain {n : Nat} : List (Form n) → Form n → Form n
  | [], R => R
  | p::ps, R => .and p (chain ps R)

theorem chain_skip {n : Nat} {Γ : List (Form n)} (ps : List (Form n)) (R : Form n)
    (h : Derives Γ (.not (chain ps R))) (hp : ∀ p ∈ ps, Derives Γ p) :
    Derives Γ (.not R) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    exact ih (proved_skip h (hp p (by simp))) (by
      intro q hq
      exact hp q (by simp [hq]))

-- Explicit object case split combines local branch contradiction proofs.
theorem guard_cases {n : Nat} {Γ : List (Form n)} (C R : Form n)
    (yes : Derives (C::Γ) R) (no : Derives ((.not C)::Γ) R) :
    Derives Γ R := by
  have em : Derives Γ (.or C (.not C)) := by
    apply Derives.dne
    apply Derives.notI
    have hnot : Derives ((.not (.or C (.not C)))::Γ) (.not (.or C (.not C))) :=
      Derives.hyp (by simp)
    have nc : Derives ((.not (.or C (.not C)))::Γ) (.not C) := by
      apply Derives.notI
      have hc : Derives (C::(.not (.or C (.not C)))::Γ) C := Derives.hyp (by simp)
      have hn : Derives (C::(.not (.or C (.not C)))::Γ) (.not (.or C (.not C))) :=
        Derives.hyp (by simp)
      exact Derives.notE hn (Derives.orL hc)
    exact Derives.notE (Derives.weak (by intro x hx; simp [hx]) hnot) (Derives.orR nc)
  exact Derives.orE em yes no

#print axioms guard_skip
#print axioms guard_skip_subst
#print axioms canonical_active
#print axioms proved_skip
#print axioms proved_skip_subst
#print axioms chain_skip
#print axioms guard_cases
end L2166Object
