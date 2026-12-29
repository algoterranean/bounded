import Std
namespace Z1931

def Agree (S : Nat → Prop) (x y : Nat → Bool) : Prop :=
  ∀ i, S i → x i = y i

/-- A partial genuine implicant makes every completion satisfying. -/
theorem implicant_completion {C : Type} (lit : C → Nat → Bool → Prop)
    (S : Nat → Prop) (actual out : Nat → Bool)
    (h : ∀ cl : C, ∃ i b, lit cl i b ∧ S i ∧ actual i = b)
    (agree : Agree S actual out) :
    ∀ cl : C, ∃ i b, lit cl i b ∧ out i = b := by
  intro c
  obtain ⟨i,b,hl,hi,hv⟩ := h c
  exact ⟨i,b,hl,(agree i hi).symm.trans hv⟩

/-- A maximal matching's endpoints cover every primal edge; the
    constructive greedy maximality check is the premise. -/
theorem matching_cover (edge : Nat → Nat → Prop)
    (covered : Nat → Prop)
    (maximal : ∀ i j, edge i j → ¬ (¬ covered i ∧ ¬ covered j)) :
    ∀ i j, edge i j → covered i ∨ covered j := by
  intro i j he
  classical
  by_cases hi : covered i
  · exact Or.inl hi
  · by_cases hj : covered j
    · exact Or.inr hj
    · exact False.elim ((maximal i j he) ⟨hi,hj⟩)

/-- After pinning a primal vertex cover, a residual clause cannot
    contain two distinct still-unknown variables. -/
theorem residual_unit {C : Type} (occ : C → Nat → Prop)
    (edge : Nat → Nat → Prop) (known : Nat → Prop)
    (primal : ∀ c i j, occ c i → occ c j → i ≠ j → edge i j)
    (cover : ∀ i j, edge i j → known i ∨ known j)
    (c : C) (i j : Nat) (hi : occ c i) (hj : occ c j)
    (ui : ¬ known i) (uj : ¬ known j) : i = j := by
  classical
  by_cases h : i = j
  · exact h
  · exact False.elim ((cover i j (primal c i j hi hj h)).elim ui uj)

/-- Structural hitting-set advice: a new unsatisfied clause always has
    an implicant literal not already known true. -/
theorem unknown_hitter {C : Type} (lit : C → Nat → Bool → Prop)
    (hit : Nat → Bool → Prop) (knownTrue : Nat → Bool → Prop)
    (c : C) (h : ∃ i b, lit c i b ∧ hit i b)
    (notcovered : ∀ i b, lit c i b → ¬ knownTrue i b) :
    ∃ i b, lit c i b ∧ hit i b ∧ ¬ knownTrue i b := by
  obtain ⟨i,b,hi,hb⟩ := h
  exact ⟨i,b,hi,hb,notcovered i b hi⟩

/-- A witness-preserving disjoint component merge is honest: each
    clause is satisfied by its own genuine locword component. -/
theorem component_merge {C : Type} (owner : Nat → Nat)
    (component : C → Nat) (lit : C → Nat → Bool → Prop)
    (locword : Nat → Nat → Bool)
    (scope : ∀ c i b, lit c i b → owner i = component c)
    (h : ∀ c, ∃ i b, lit c i b ∧ locword (component c) i = b) :
    ∀ c, ∃ i b, lit c i b ∧ locword (owner i) i = b := by
  intro c
  obtain ⟨i,b,hi,hb⟩ := h c
  exact ⟨i,b,hi,by simpa [scope c i b hi] using hb⟩

#print axioms implicant_completion
#print axioms matching_cover
#print axioms residual_unit
#print axioms unknown_hitter
#print axioms component_merge
end Z1931
