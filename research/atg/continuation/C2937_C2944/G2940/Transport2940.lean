import Std
namespace ATG.Transport2940

-- These are actual projections and completions of two literal encodings.
-- The stronger bijection condition is not needed for the replay theorem.
theorem two_way_nonempty {X Y : Type}
    (A : X → Prop) (B : Y → Prop) (f : X → Y) (g : Y → X)
    (hf : ∀ x, A x → B (f x)) (hg : ∀ y, B y → A (g y)) :
    (∃ x, A x) ↔ (∃ y, B y) := by
  constructor
  · rintro ⟨x,hx⟩; exact ⟨f x,hf x hx⟩
  · rintro ⟨y,hy⟩; exact ⟨g y,hg y hy⟩

-- If NO on A has genuine valid history for a dummy challenge, it cannot
-- have a valid native response when a B witness is transported back.
theorem no_then_yes {X Y : Type}
    (A : X → Prop) (B : Y → Prop) (g : Y → X)
    (hg : ∀ y, B y → A (g y))
    (noReply : X → Prop) (hno : ∀ x, noReply x ↔ ¬ A x)
    (dummy : X) (hd : ¬ A dummy) (y : Y) (hy : B y) :
    noReply dummy ∧ ¬ noReply (g y) :=
  ⟨(hno dummy).2 hd,fun h => (hno (g y)).1 h (hg y hy)⟩

theorem yes_then_no {X Y : Type}
    (A : X → Prop) (B : Y → Prop) (f : X → Y)
    (hf : ∀ x, A x → B (f x))
    (noReply : Y → Prop) (hno : ∀ y, noReply y ↔ ¬ B y)
    (x : X) (hx : A x) :
    ¬ noReply (f x) := fun h => (hno (f x)).1 h (hf x hx)

theorem nonadaptive_consistency {X : Type} (A : X → Prop)
    [DecidablePred A] (xs : List X) (noReply : X → Prop)
    (hno : ∀ x, noReply x ↔ ¬ A x) :
    (∀ x ∈ xs, noReply x) ↔ ¬ ∃ x ∈ xs, A x := by
  constructor
  · intro hh h
    obtain ⟨x,hx,ha⟩ := h
    exact (hno x).1 (hh x hx) ha
  · intro h x hx
    exact (hno x).2 (fun ha => h ⟨x,hx,ha⟩)

-- The concrete nonlinear Boolean seed change is reversible.
def perm (a b c : Bool) : Bool × Bool × Bool :=
  let d := c ^^ (a && b)
  (a, b ^^ d, d)
def unperm (a b c : Bool) : Bool × Bool × Bool :=
  let d := b ^^ c
  (a,d,c ^^ (a && d))

theorem left_inverse (a b c : Bool) :
    unperm (perm a b c).1 (perm a b c).2.1 (perm a b c).2.2 = (a,b,c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem right_inverse (a b c : Bool) :
    perm (unperm a b c).1 (unperm a b c).2.1 (unperm a b c).2.2 = (a,b,c) := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms two_way_nonempty
#print axioms no_then_yes
#print axioms yes_then_no
#print axioms nonadaptive_consistency
#print axioms left_inverse
#print axioms right_inverse
end ATG.Transport2940
