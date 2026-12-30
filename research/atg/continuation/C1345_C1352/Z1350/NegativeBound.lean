import Lean

theorem negative_record_disjunction {W Z : Type} [Nonempty W] [Nonempty Z]
    (V : W → Prop) (BR : Z → Prop) :
    ((∀ w, ¬V w) → ∃ z, BR z) ↔
      (∃ w z, V w ∨ BR z) := by
  classical
  constructor
  · intro h
    by_cases ex : ∃ w, V w
    · obtain ⟨w,hw⟩ := ex
      exact ⟨w, Classical.choice ‹Nonempty Z›, Or.inl hw⟩
    · have hn : ∀ w, ¬V w := by intro w hw; exact ex ⟨w,hw⟩
      obtain ⟨z,hz⟩ := h hn
      exact ⟨Classical.choice ‹Nonempty W›,z,Or.inr hz⟩
  · intro h hn
    obtain ⟨w,z,hw | hz⟩ := h
    · exact False.elim (hn w hw)
    · exact ⟨z,hz⟩

theorem represented_alternative {W Z : Type}
    (V : W → Prop) (BR : Z → Prop) (w : W) (z : Z)
    (hn : ∀ w, ¬V w) (ha : V w ∨ BR z) : BR z := by
  rcases ha with hw | hz
  · exact False.elim (hn w hw)
  · exact hz

theorem certified_no_safe {P W : Type} (B : P → Prop)
    (V : P → W → Prop) (sound : ∀ p, B p → ∀ w, ¬V p w)
    (p : P) (hb : B p) (w : W) : ¬V p w := sound p hb w

theorem constant_procedure_equivalence {P W : Type}
    (B : P → Prop) (V : P → W → Prop)
    (h : ∀ f : P → W, ∀ p, B p → ¬V p (f p)) :
    ∀ p, B p → ∀ w, ¬V p w := by
  intro p hb w
  exact h (fun _ => w) p hb

theorem changed_term_label_counterexample :
    ∃ codeKey : Nat → Nat, ∃ old new : Nat, old ≠ new ∧
      codeKey old ≠ codeKey new ∧ codeKey new ∉ [codeKey old] := by
  exact ⟨id, 0, 1, by decide, by decide, by decide⟩

#print axioms negative_record_disjunction
#print axioms represented_alternative
#print axioms certified_no_safe
#print axioms constant_procedure_equivalence
#print axioms changed_term_label_counterexample
