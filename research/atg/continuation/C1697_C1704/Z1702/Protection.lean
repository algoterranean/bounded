import Std
namespace Z1702

/-- Any standard-sound guarded verifier is itself an absolute checker. -/
theorem guarded_sound {E P F C S : Type} (G : E → P → F → S → Prop)
    (V : E → P → F → C → Prop) (SAT : F → Prop)
    (h : ∀ e p f s c, G e p f s → V e p f c → ¬ SAT f) :
    ∀ f, (∃ e p s c, G e p f s ∧ V e p f c) → ¬SAT f := by
  intro f hc
  rcases hc with ⟨e,p,s,c,hg,hv⟩
  exact h e p f s c hg hv

theorem protected_guard_impossible {E P F C S : Type}
    (G : E → P → F → S → Prop) (V : E → P → F → C → Prop)
    (A : F) (homit : ¬ ∃ e p s c, G e p A s ∧ V e p A c)
    (e : E) (p : P) (c : C) (hv : V e p A c) : ∀ s, ¬G e p A s := by
  intro s hg
  exact homit ⟨e,p,s,c,hg,hv⟩

/-- Old rank header alone forces q below the entire record length. -/
theorem rank_header_bound (q b W : Nat) (hb : 0 < b)
    (hW : (q+2)*b ≤ W) : q ≤ W := by
  have h := Nat.mul_le_mul_left (q+2) (show 1 ≤ b by omega)
  rw [Nat.mul_one] at h
  omega

/-- Given fixed model-relative selection, actual return sign is exact. -/
theorem select_sign {F C W : Type} (V : F → C → Prop)
    (SAT : F → W → Prop) (sel : F → C)
    (complete : ∀ f, (¬∃ w, SAT f w) → V f (sel f))
    (safe : ∀ f c, V f c → ¬∃ w, SAT f w)
    (f : F) : (V f (sel f) ↔ ¬∃ w, SAT f w) ∧
      ((¬V f (sel f)) → ∃ w, SAT f w) := by
  classical
  constructor
  · exact ⟨safe f (sel f),complete f⟩
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (complete f hn)

theorem table_outside_failure {F C : Type} (table : List F) (A : F)
    (accept : F → C → Prop) (outside : ∀ f, f ∉ table → ∀ c, ¬accept f c)
    (h : A ∉ table) : ¬ ∃ c, accept A c := by
  intro hc
  obtain ⟨c,hc⟩ := hc
  exact outside A h c hc

#print axioms guarded_sound
#print axioms protected_guard_impossible
#print axioms rank_header_bound
#print axioms select_sign
#print axioms table_outside_failure
end Z1702
