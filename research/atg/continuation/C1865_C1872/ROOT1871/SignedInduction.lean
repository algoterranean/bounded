import Std
namespace SignedInduction

/-- A signed definition gives both existential and universal presentations. -/
theorem signed_dual {A B : Type} (θ : Prop) (Pos : A → Prop) (Neg : B → Prop)
    (_hp : θ ↔ ∃ a, Pos a) (hn : ¬θ ↔ ∃ b, Neg b) :
    θ ↔ ∀ b, ¬ Neg b := by
  constructor
  · intro h b hb; exact ((hn.mpr ⟨b,hb⟩) h)
  · intro h; classical
    apply Classical.byContradiction
    intro hθ
    obtain ⟨b,hb⟩ := hn.mp hθ
    exact h b hb

/-- Fixed finite conjunction of two signed definitions does not need batch choice. -/
theorem and_positive {A B : Type} (P Q : Prop) (PosP : A → Prop) (PosQ : B → Prop)
    (hp : P ↔ ∃ a, PosP a) (hq : Q ↔ ∃ b, PosQ b) :
    (P ∧ Q) ↔ ∃ a b, PosP a ∧ PosQ b := by
  constructor
  · intro h; obtain ⟨a,ha⟩ := hp.mp h.1; obtain ⟨b,hb⟩ := hq.mp h.2; exact ⟨a,b,ha,hb⟩
  · intro h; obtain ⟨a,b,ha,hb⟩ := h; exact ⟨hp.mpr ⟨a,ha⟩,hq.mpr ⟨b,hb⟩⟩

/-- Under a genuine NP query projection/lift and both certificate polarities, the
    actual negative certificate witnesses absence of the original relation. -/
theorem cook_signed_absence {A W C : Type} (R : A → Prop) (Val : W → Prop) (Accept : C → Prop)
    (proj : ∀ w, Val w → ∃ a, R a) (lift : ∀ a, R a → ∃ w, Val w)
    (complete : (∃ w, Val w) ∨ (∃ c, Accept c))
    (safe : ∀ w c, Val w → Accept c → False) :
    (¬∃ a, R a) ↔ ∃ c, Accept c := by
  constructor
  · intro h; cases complete with
    | inl hp => obtain ⟨w,hw⟩ := hp; exact False.elim (h (proj w hw))
    | inr hn => exact hn
  · intro h hp; obtain ⟨c,hc⟩ := h; obtain ⟨a,ha⟩ := hp; obtain ⟨w,hw⟩ := lift a ha; exact safe w c hw hc

def ExistsIn (P : Nat → Prop) (l r : Nat) : Prop := ∃ i, l ≤ i ∧ i ≤ r ∧ P i

def PrefixEmpty (P : Nat → Prop) (l : Nat) : Prop := ∀ i, i < l → ¬ P i

/-- An actual negative left-half answer preserves the invariant on the chosen right half. -/
theorem interval_right (P : Nat → Prop) (l m r : Nat)
    (haveOne : ExistsIn P l r) (pre : PrefixEmpty P l)
    (leftEmpty : ¬ ExistsIn P l m) :
    ExistsIn P (m+1) r ∧ PrefixEmpty P (m+1) := by
  constructor
  · obtain ⟨i,hlo,hhi,hp⟩ := haveOne
    have hgt : m < i := by
      by_cases h : m < i
      · exact h
      · exact False.elim (leftEmpty ⟨i,hlo,Nat.le_of_not_gt h,hp⟩)
    exact ⟨i,Nat.succ_le_of_lt hgt,hhi,hp⟩
  · intro i hi hp
    by_cases h : i < l
    · exact pre i h hp
    · exact leftEmpty ⟨i,Nat.le_of_not_gt h,Nat.le_of_lt_succ hi,hp⟩

theorem final_min (P : Nat → Prop) (i : Nat) (last : ExistsIn P i i)
    (pre : PrefixEmpty P i) : P i ∧ ∀ j, j < i → ¬ P j := by
  obtain ⟨j,h1,h2,hp⟩ := last
  have e : j = i := Nat.le_antisymm h2 h1
  exact ⟨e ▸ hp,pre⟩

#print axioms signed_dual
#print axioms and_positive
#print axioms cook_signed_absence
#print axioms interval_right
#print axioms final_min
end SignedInduction
