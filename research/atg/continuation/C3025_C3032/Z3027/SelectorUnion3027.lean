import Std
namespace ATG.SelectorUnion3027

abbrev Graph (X Y : Type) := X → Y → Prop

def Functional {X Y : Type} (G : Graph X Y) : Prop :=
  ∀ x y z, G x y → G x z → y = z

def Valid {X Y : Type} (R G : Graph X Y) : Prop :=
  ∀ x y, G x y → R x y

def Extends {X Y : Type} (G H : Graph X Y) : Prop :=
  ∀ x y, G x y → H x y

def Compatible {X Y : Type} (G H : Graph X Y) : Prop :=
  ∀ x y z, G x y → H x z → y = z

def join {X Y : Type} (G H : Graph X Y) : Graph X Y :=
  fun x y => G x y ∨ H x y

theorem join_functional {X Y : Type} {G H : Graph X Y}
    (hg : Functional G) (hh : Functional H) (hgh : Compatible G H) :
    Functional (join G H) := by
  intro x y z hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact hg x y z hy hz
  · exact hgh x y z hy hz
  · exact (hgh x z y hz hy).symm
  · exact hh x y z hy hz

theorem join_valid {X Y : Type} {R G H : Graph X Y}
    (hg : Valid R G) (hh : Valid R H) : Valid R (join G H) := by
  intro x y hy
  exact hy.elim (hg x y) (hh x y)

theorem join_extends {X Y : Type} (G H : Graph X Y) :
    Extends G (join G H) ∧ Extends H (join G H) :=
  ⟨fun _ _ h => Or.inl h, fun _ _ h => Or.inr h⟩

-- Stages are externally indexed by standard Nat. Each graph may be the
-- represented-entry graph of a nonstandard-length checked physical table.
def union {X Y : Type} (seq : Nat → Graph X Y) : Graph X Y :=
  fun x y => ∃ n, seq n x y

theorem union_functional {X Y : Type} (seq : Nat → Graph X Y)
    (hs : ∀ n, Functional (seq n))
    (mono : ∀ n m, n ≤ m → Extends (seq n) (seq m)) :
    Functional (union seq) := by
  intro x y z hy hz
  obtain ⟨n,hn⟩ := hy
  obtain ⟨m,hm⟩ := hz
  cases Nat.le_total n m with
  | inl h => exact hs m x y z (mono n m h x y hn) hm
  | inr h => exact hs n x y z hn (mono m n h x z hm)

theorem union_valid {X Y : Type} (R : Graph X Y) (seq : Nat → Graph X Y)
    (hs : ∀ n, Valid R (seq n)) : Valid R (union seq) := by
  intro x y h
  obtain ⟨n,hn⟩ := h
  exact hs n x y hn

-- All valid choices, not any specific fixed selector. If the represented
-- relation is total we can extend any coherent partial graph to a selector.
theorem selector_extend {X Y : Type} (R G : Graph X Y)
    (total : ∀ x, ∃ y, R x y) (valid : Valid R G) (func : Functional G) :
    ∃ f : X → Y, (∀ x, R x (f x)) ∧ (∀ x y, G x y → f x = y) := by
  classical
  have h : ∀ x, ∃ y, R x y ∧ ∀ z, G x z → y = z := by
    intro x
    by_cases hg : ∃ y, G x y
    · obtain ⟨y,hy⟩ := hg
      exact ⟨y,valid x y hy,fun z hz => func x y z hy hz⟩
    · obtain ⟨y,hy⟩ := total x
      exact ⟨y,hy,fun z hz => False.elim (hg ⟨z,hz⟩)⟩
  let f : X → Y := fun x => Classical.choose (h x)
  refine ⟨f,?_ , ?_⟩
  · intro x
    exact (Classical.choose_spec (h x)).1
  · intro x y hy
    exact (Classical.choose_spec (h x)).2 y hy

theorem scheduled_selector {X Y : Type} (R : Graph X Y) (seq : Nat → Graph X Y)
    (total : ∀ x, ∃ y, R x y)
    (hs : ∀ n, Functional (seq n))
    (hv : ∀ n, Valid R (seq n))
    (mono : ∀ n m, n ≤ m → Extends (seq n) (seq m)) :
    ∃ f : X → Y, (∀ x, R x (f x)) ∧ ∀ n x y, seq n x y → f x = y := by
  obtain ⟨f,ht,hf⟩ := selector_extend R (union seq) total
    (union_valid R seq hv) (union_functional seq hs mono)
  exact ⟨f,ht,fun n x y h => hf x y ⟨n,h⟩⟩

#print axioms join_functional
#print axioms join_valid
#print axioms join_extends
#print axioms union_functional
#print axioms union_valid
#print axioms selector_extend
#print axioms scheduled_selector
end ATG.SelectorUnion3027
