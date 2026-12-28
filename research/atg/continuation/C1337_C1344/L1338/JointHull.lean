/- Abstract closure support only. Not a formalization of compactness,
   T_iter clocks, actual native dovetail, or bounded arithmetic. -/
theorem all_pairs_ambient {F W Z A : Type}
    (inF : F → Prop) (inW : W → Prop)
    (f : A → F) (w : A → W) (Q : F → W → Z → Prop)
    (cover : ∀ x y, inF x → inW y → ∃ a, f a = x ∧ w a = y)
    (clauses : ∀ a, ∃ z, Q (f a) (w a) z) :
    ∀ x y, inF x → inW y → ∃ z, Q x y z := by
  intro x y hx hy
  obtain ⟨a,hf,hw⟩ := cover x y hx hy
  simpa [hf,hw] using clauses a

theorem positive_pairs_in_hull {F W Z A : Type}
    (inF : F → Prop) (inW : W → Prop) (inZ : Z → Prop)
    (V : F → W → Prop) (R YES : F → Z → Prop)
    (f : A → F) (w : A → W) (h : A → Z)
    (cover : ∀ x y, inF x → inW y → ∃ a, f a = x ∧ w a = y)
    (decoderClosed : ∀ a, inZ (h a))
    (clauses : ∀ a, V (f a) (w a) → R (f a) (h a) ∧ YES (f a) (h a)) :
    ∀ x y, inF x → inW y → V x y →
      ∃ z, inZ z ∧ R x z ∧ YES x z := by
  intro x y hx hy hv
  obtain ⟨a,hf,hw⟩ := cover x y hx hy
  have hs := clauses a (by simpa [hf,hw] using hv)
  exact ⟨h a, decoderClosed a, by simpa [hf] using hs⟩

theorem no_negative_decoder_when_record_long {Z : Type}
    (R : Z → Prop) (size : Z → Nat) (cap : Nat) (z : Z)
    (recordLong : ∀ y, R y → cap < size y)
    (decoderShort : size z ≤ cap) : ¬ R z := by
  intro h
  exact Nat.not_lt_of_ge decoderShort (recordLong z h)

#print axioms all_pairs_ambient
#print axioms positive_pairs_in_hull
#print axioms no_negative_decoder_when_record_long
