import Std
namespace Annotation
inductive Verdict where | yes | no | unknown
deriving DecidableEq

theorem decisive_correct {F Z : Type} (Sat : F → Prop) (run : F → Z → Verdict)
    (soundYes : ∀ f z, run f z = .yes → Sat f)
    (soundNo : ∀ f z, run f z = .no → ¬ Sat f)
    (complete : ∀ f, ∃ z, run f z = .yes ∨ run f z = .no)
    (f : F) : Sat f ↔ ∃ z, run f z = .yes := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := complete f
    cases hz with
    | inl hy => exact ⟨z,hy⟩
    | inr hn => exact False.elim (soundNo f z hn h)
  · intro h
    obtain ⟨z,hy⟩ := h
    exact soundYes f z hy

theorem decisive_no {F Z : Type} (Sat : F → Prop) (run : F → Z → Verdict)
    (soundYes : ∀ f z, run f z = .yes → Sat f)
    (soundNo : ∀ f z, run f z = .no → ¬ Sat f)
    (complete : ∀ f, ∃ z, run f z = .yes ∨ run f z = .no)
    (f : F) : (¬ Sat f) ↔ ∃ z, run f z = .no := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := complete f
    cases hz with
    | inl hy => exact False.elim (h (soundYes f z hy))
    | inr hn => exact ⟨z,hn⟩
  · intro h
    obtain ⟨z,hn⟩ := h
    exact soundNo f z hn

theorem no_menu {F Z : Type} (Neg : F → Prop) (run : F → Z → Verdict)
    (len : Z → Nat) (A : List Z) (bound : Nat)
    (listBound : ∀ z ∈ A, len z ≤ bound)
    (floor : ∃ f, Neg f ∧ ∀ z, run f z = .no → bound < len z)
    (safe : ∀ f z, Neg f → run f z ≠ .yes) :
    ∃ f, ∀ z ∈ A, run f z = .unknown := by
  obtain ⟨f,hf,hfloor⟩ := floor
  refine ⟨f,?_⟩
  intro z hz
  cases h : run f z with
  | yes => exact False.elim (safe f z hf h)
  | no => exact False.elim (Nat.not_lt_of_ge (listBound z hz) (hfloor z h))
  | unknown => rfl

theorem no_uniform_menu {F Z : Type}
    (small Neg : F → Prop) (run : F → Z → Verdict) (len : Z → Nat)
    (M : F → List Z) (K : Nat)
    (bound : ∀ f, small f → ∀ z ∈ M f, len z ≤ K)
    (floor : ∃ f, small f ∧ Neg f ∧ ∀ z, run f z = .no → K < len z)
    (safe : ∀ f z, Neg f → run f z ≠ .yes) :
    ∃ f, small f ∧ ∀ z ∈ M f, run f z = .unknown := by
  obtain ⟨f,hs,hn,hfloor⟩ := floor
  refine ⟨f,hs,?_⟩
  intro z hz
  cases hv : run f z with
  | yes => exact False.elim (safe f z hn hv)
  | no => exact False.elim (Nat.not_lt_of_ge (bound f hs z hz) (hfloor z hv))
  | unknown => rfl

theorem fixed_tuple_bound (len C B : Nat) (hp : len ≤ C) (hb : C < B) : len ≤ B :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt hp hb)

#print axioms decisive_correct
#print axioms decisive_no
#print axioms no_menu
#print axioms no_uniform_menu
#print axioms fixed_tuple_bound
end Annotation
