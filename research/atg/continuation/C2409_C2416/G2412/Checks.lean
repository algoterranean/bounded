import Std
namespace G2412

theorem adjacent_refutes_step (P : Nat → Prop) (x : Nat)
    (hp : P (x/2)) (hn : ¬P x) : ¬∀ y, P (y/2) → P y := by
  intro h
  exact hn (h x hp)

theorem certified_pind (P : Nat → Prop) (a : Nat)
    (fallback : P 0 → ¬P a → ∃ x, P (x/2) ∧ ¬P x)
    (base : P 0) (step : ∀ x, P (x/2) → P x) : P a := by
  by_cases h : P a
  · exact h
  · obtain ⟨x, hp, hn⟩ := fallback base h
    exact False.elim (hn (step x hp))

theorem mid_updates (lo mid hi : Nat) (P : Nat → Prop)
    (hl : P lo) (hr : ¬P hi) (hm1 : lo < mid) (hm2 : mid < hi) :
    (P mid → P mid ∧ ¬P hi ∧ hi-mid<hi-lo) ∧
    (¬P mid → P lo ∧ ¬P mid ∧ mid-lo<hi-lo) := by
  constructor
  · intro hm; exact ⟨hm,hr,by omega⟩
  · intro hm; exact ⟨hl,hm,by omega⟩

theorem no_advice_conflict {A F C W : Type} (R : F → C → Prop) (V : F → W → Prop)
    (f : A → F) (c : A → C) (w : A → W)
    (selected : W) (suc : (∃ a, R (f a) (c a) ∧ V (f a) (w a)) →
      ∃ F' C', R F' C' ∧ V F' selected)
    (safe : ∀ F' C', R F' C' → ¬V F' selected) :
    ∀ a, R (f a) (c a) → ¬V (f a) (w a) := by
  intro a hR hV
  obtain ⟨F',C',hR',hV'⟩ := suc ⟨a,hR,hV⟩
  exact safe F' C' hR' hV'

theorem prefix_projection (a i : Nat) (h : i < a) :
    (a + 1 - (i+1)) + 1 = a + 1 - i := by omega

theorem bounded_exists_transfer {A B : Type}
    (embed : A → B) (H : A → Prop) (M C : B → Prop)
    (absol : ∀ a, H a ↔ M (embed a))
    (cert : ∀ b, C b → M b)
    (compile : (∃ b, M b) → ∃ b, C b)
    (project : (∃ b, C b) → ∃ a, C (embed a)) :
    (∃ a, H a) ↔ ∃ b, M b := by
  constructor
  · intro ⟨a,ha⟩; exact ⟨embed a,(absol a).mp ha⟩
  · intro hb; obtain ⟨a,hc⟩ := project (compile hb)
    exact ⟨a,(absol a).mpr (cert _ hc)⟩

#print axioms bounded_exists_transfer
#print axioms adjacent_refutes_step
#print axioms certified_pind
#print axioms mid_updates
#print axioms no_advice_conflict
#print axioms prefix_projection
end G2412
