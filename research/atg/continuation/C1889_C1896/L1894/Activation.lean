import Std
namespace L1894

/-- Every actual active vertex is in the checked maximal activation mask. -/
theorem maximum_sound {I : Type} (active possible mandatory : I → Prop)
    (complete : ∀ i, active i → possible i)
    (req : ∀ i, mandatory i → active i) :
    ∀ i, mandatory i → possible i := fun i hi => complete i (req i hi)

/-- A mandatory impossible vertex refutes every witness obeying the actual masks. -/
theorem reject_mandatory {I : Type} (active possible mandatory : I → Prop)
    (complete : ∀ i, active i → possible i)
    (req : ∀ i, mandatory i → active i)
    (bad : ∃ i, mandatory i ∧ ¬ possible i) : False := by
  rcases bad with ⟨i,hm,hp⟩
  exact hp (complete i (req i hm))

/-- A computed feasible zero prefix cannot be discarded by a correct feasibility oracle. -/
theorem greedy_min {W I : Type} (Valid : W → Prop) (lt : W → W → Prop)
    (w : W) (Branch : I → W → Prop) (rejected : I → Prop)
    (diff : ∀ z, lt z w → ∃ i, rejected i ∧ Branch i z)
    (safe : ∀ i z, rejected i → Branch i z → ¬ Valid z) :
    ∀ z, Valid z → ¬ lt z w := by
  intro z hz hlt
  rcases diff z hlt with ⟨i,hr,hb⟩
  exact safe i z hr hb hz

/-- A fixed old standard column is eventually included in every new prefix. -/
theorem old_column (t k c : Nat) (h : t < k) (hc : k ≤ c) : t < c :=
  Nat.lt_of_lt_of_le h hc

/-- A cell in a prefix cutoff bounded by a fixed standard bound stays within that bound. -/
theorem prefix_bound (t c bound : Nat) (h : t < c) (hc : c ≤ bound) : t < bound :=
  Nat.lt_of_lt_of_le h hc

/-- A signed negative leaf and positive unique witnesses give correct local active payload. -/
theorem leaf_unique {W : Type} (Val : W → Prop) (stored actual : W)
    (uniq : ∀ a b, Val a → Val b → a=b) (hs : Val stored) (ha : Val actual) :
    actual=stored := uniq actual stored ha hs

#print axioms maximum_sound
#print axioms reject_mandatory
#print axioms greedy_min
#print axioms old_column
#print axioms prefix_bound
#print axioms leaf_unique
end L1894
