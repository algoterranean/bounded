import Std
namespace L1918

/-- The model-specific accepted record is sound on genuine assignments,
    irrespective of the later resource-bound test. -/
theorem relative_sound {F W C : Type} (Valid : F → W → Prop)
    (Accept : F → C → Prop) (certSound : ∀ f c w, Accept f c → ¬ Valid f w)
    (f : F) (c : C) (w : W) (hc : Accept f c) :
    ¬ Valid f w := certSound f c w hc

/-- Moving from all accepted records to capped accepted records does not weaken
    soundness; completeness requires a separate bound for the actual witness. -/
theorem capped_complete {F W C : Type} (Valid : F → W → Prop)
    (Accept Cap : F → C → Prop)
    (hs : ∀ f c w, Accept f c → ¬ Valid f w)
    (hc : ∀ f, (∀ w, ¬ Valid f w) → ∃ c, Accept f c)
    (hb : ∀ f c, Accept f c → Cap f c)
    (f : F) : (∀ w, ¬ Valid f w) ↔ ∃ c, Accept f c ∧ Cap f c := by
  constructor
  · intro h
    rcases hc f h with ⟨c,hac⟩
    exact ⟨c,hac,hb f c hac⟩
  · intro h w
    rcases h with ⟨c,hac,_⟩
    exact hs f c w hac

/-- One tagged negative-guard omission preserves every individual guard. -/
theorem tagged_omissions {I X Z : Type} (Bad : I → X → Prop)
    (Tag : Z → Prop) (encode : I → X → Z)
    (ok : ∀ i x, Bad i x → Tag (encode i x))
    (omitted : ∀ z, ¬ Tag z) : ∀ i x, ¬ Bad i x := by
  intro i x h
  exact omitted _ (ok i x h)

/-- Reflection of a witnessed open relation gives the corresponding total-search
    preservation over the old domain. -/
theorem reflects_total {M N : Type} (emb : M → N) (P : M → M → Prop)
    (Q : N → N → Prop)
    (reflect : ∀ m, (∃ n, Q (emb m) n) → ∃ x, P m x)
    (total : ∀ n, ∃ x, Q n x) : ∀ m, ∃ x, P m x :=
  fun m => reflect m (total (emb m))

/-- If a known upper bound's bitlength fits the unary degree, so does every
    smaller represented record length via monotonicity of bitlength. -/
theorem early_cap (len upper degree : Nat) (bl : Nat → Nat)
    (mono : ∀ a b, a ≤ b → bl a ≤ bl b)
    (hl : len ≤ upper) (hu : bl upper ≤ degree) : bl len ≤ degree :=
  Nat.le_trans (mono _ _ hl) hu

#print axioms relative_sound
#print axioms capped_complete
#print axioms tagged_omissions
#print axioms reflects_total
#print axioms early_cap
end L1918
