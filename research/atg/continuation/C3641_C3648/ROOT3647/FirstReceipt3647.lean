import Mathlib.Data.List.Basic
namespace ROOT3647
-- Finite source roster indexed by a verifier tag. Only valid labelled
-- challenges can match. A later repeat never changes its first witness.
structure Query (F W : Type) where
 tag : Nat
 input : F
 witness : W
 deriving Repr
variable {F W : Type} [DecidableEq F]
def guardMatch (V : Nat → F → W → Bool) (j : Nat) (f : F) (q : Query F W) : Bool :=
  (q.tag == j) && decide (q.input=f) && V q.tag q.input q.witness
def first (V : Nat → F → W → Bool) (j : Nat) (f : F) : List (Query F W) → Option (Query F W)
  | [] => none
  | q::qs => if guardMatch V j f q then some q else first V j f qs
theorem first_sound (V : Nat → F → W → Bool) (j : Nat) (f : F)
    (qs : List (Query F W)) (q : Query F W) (h : first V j f qs=some q) :
    q∈qs ∧ q.tag=j ∧ q.input=f ∧ V j f q.witness=true := by
  induction qs with
  | nil => contradiction
  | cons a as ih =>
    by_cases hm : guardMatch V j f a=true
    · have he : a=q := by simpa [first,hm] using h
      subst a
      have hk : q.tag=j ∧ q.input=f ∧ V q.tag q.input q.witness=true := by
        simpa [guardMatch,Bool.and_eq_true,and_assoc] using hm
      exact ⟨by simp,hk.1,hk.2.1,by simpa [hk.1,hk.2.1] using hk.2.2⟩
    · have hh : first V j f as=some q := by simpa [first,hm] using h
      exact ⟨List.mem_cons_of_mem _ (ih hh).1,(ih hh).2⟩
theorem first_append_found (V : Nat → F → W → Bool) (j : Nat) (f : F)
    (xs ys : List (Query F W)) (q : Query F W)
    (h:first V j f xs=some q) : first V j f (xs++ys)=some q := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    by_cases hm : guardMatch V j f a=true
    · simpa [first,hm] using h
    · have hh : first V j f as=some q := by simpa [first,hm] using h
      simpa [first,hm] using ih hh
theorem first_append_empty (V : Nat → F → W → Bool) (j : Nat) (f : F)
    (xs ys : List (Query F W)) (h:first V j f xs=none) :
    first V j f (xs++ys)=first V j f ys := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases hm : guardMatch V j f a=true
    · simp [first,hm] at h
    · have hh : first V j f as=none := by simpa [first,hm] using h
      simpa [first,hm] using ih hh
theorem own_valid_has_first (V : Nat → F → W → Bool) (xs : List (Query F W))
    (q : Query F W) (hv : V q.tag q.input q.witness=true) :
    ∃ a, first V q.tag q.input (xs++[q])=some a ∧
      V q.tag q.input a.witness=true := by
  cases h : first V q.tag q.input xs with
  | none =>
    refine ⟨q,?_,hv⟩
    rw [first_append_empty V q.tag q.input xs [q] h]
    simp [first,guardMatch,hv]
  | some a =>
    exact ⟨a,first_append_found V q.tag q.input xs [q] a h,(first_sound V q.tag q.input xs a h).2.2.2⟩
#print axioms first_sound
#print axioms first_append_found
#print axioms first_append_empty
#print axioms own_valid_has_first
end ROOT3647
