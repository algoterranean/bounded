import Std
namespace Z2051

theorem equal_rank_nested {A : Type} (E F : A → Prop) [DecidablePred F]
    (rE rF : Nat) (sub : ∀ a, F a → E a)
    (strict_rank : (∃ a, E a ∧ ¬ F a) → rE < rF) (hr : rE=rF) :
    ∀ a, E a ↔ F a := by
  intro a
  constructor
  · intro ha
    by_cases hf : F a
    · exact hf
    · have h := strict_rank ⟨a,ha,hf⟩
      rw [hr] at h
      exact False.elim ((Nat.lt_irrefl rF) h)
  · exact sub a

theorem same_envelope_truth {A B C : Type} (F : A → Prop) (G : B → Prop)
    (Leaf E1 E2 : C → Prop)
    (f : (∃ a, F a) ↔ ∃ c, Leaf c ∧ E1 c)
    (g : (∃ b, G b) ↔ ∃ c, Leaf c ∧ E2 c)
    (same : ∀ c, E1 c ↔ E2 c) :
    (∃ a, F a) ↔ (∃ b, G b) := by
  constructor
  · intro h
    obtain ⟨c,hl,he⟩ := f.mp h
    exact g.mpr ⟨c,hl,(same c).mp he⟩
  · intro h
    obtain ⟨c,hl,he⟩ := g.mp h
    exact f.mpr ⟨c,hl,(same c).mpr he⟩

theorem semantic_repeat_correct (s : Bool) (F G : Prop)
    (same : F ↔ G) (ok : (s=true) ↔ F) : (s=true) ↔ G :=
  ok.trans same

theorem actual_fresh_rank {A : Type} (E F : A → Prop) (rE rF : Nat)
    (strict : ∃ a, E a ∧ ¬ F a)
    (rank : (∃ a, E a ∧ ¬ F a) → rE < rF) :
    rE < rF := rank strict

theorem chart_empty_no {A C : Type} (F : A → Prop) (Leaf E : C → Prop)
    (f : (∃ a,F a) → ∃ c, Leaf c ∧ E c) (empty : ∀ c, ¬ E c) :
    ¬ ∃ a,F a := by
  intro h
  obtain ⟨c,_,hc⟩ := f h
  exact empty c hc

theorem fallback_or_repeat (Fresh Repeated Correct : Prop)
    (h : Fresh ∨ Repeated) (f : Fresh → Correct)
    (r : Repeated → Correct) : Correct := h.elim f r

theorem geometric_step (base ratio color : Nat) :
    base * ratio^(color+1) = base * ratio^color * ratio := by
  calc
    base * ratio^(color+1) = base * (ratio^color * ratio) := congrArg (fun x => base*x) (Nat.pow_succ ratio color)
    _ = base * ratio^color * ratio := (Nat.mul_assoc base (ratio^color) ratio).symm

#print axioms equal_rank_nested
#print axioms same_envelope_truth
#print axioms semantic_repeat_correct
#print axioms actual_fresh_rank
#print axioms chart_empty_no
#print axioms fallback_or_repeat
#print axioms geometric_step
end Z2051
