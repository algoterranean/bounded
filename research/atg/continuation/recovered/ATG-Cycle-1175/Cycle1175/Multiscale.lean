import Std
set_option autoImplicit false
namespace Cycle1175

-- Abstract pointwise form of a certificate's compatibility.
theorem diagonal_conflict {F C W : Type}
    (neg : F → C → Prop) (valid : F → W → Prop)
    (sound : ∀ f c w, neg f c → valid f w → False)
    (f : F) (c : C) (w : W)
    (hn : neg f c) (hw : valid f w) : False :=
  sound f c w hn hw

-- A witness of information cost below the target's hardness threshold
-- cannot be mapped to a witness of the target by a low-overhead decoder.
theorem short_source_no_reduction {A B : Type}
    (validA : A → Prop) (validB : B → Prop)
    (cost : A → Nat) (delta seed overhead : Nat)
    (hard : ∀ a, validA a → delta ≤ cost a)
    (b : B) (hb : validB b)
    (gap : seed + overhead < delta) :
    ¬ ∃ t : B → A, (∀ x, validB x → validA (t x)) ∧
      cost (t b) ≤ seed + overhead := by
  rintro ⟨t, hvalid, hcost⟩
  have h := hard (t b) (hvalid b hb)
  omega

-- For each source i, a witness of information cost at most sourceCost i
-- is available externally, while the advertised target has a fixed gap.
theorem no_common_anchor {A B : Type}
    (validA : A → Prop) (validB : Nat → B → Prop)
    (cost : A → Nat) (delta : Nat)
    (hard : ∀ a, validA a → delta ≤ cost a)
    (seed overhead : Nat → Nat)
    (small : ∃ i, seed i + overhead i < delta)
    (external : ∀ i, ∃ b, validB i b) :
    ¬ (∀ i, ∃ t : B → A,
      (∀ b, validB i b → validA (t b)) ∧
      (∀ b, validB i b → cost (t b) ≤ seed i + overhead i)) := by
  intro h
  obtain ⟨i, hi⟩ := small
  obtain ⟨b, hb⟩ := external i
  obtain ⟨t, ht, hc⟩ := h i
  have hz := hard (t b) (ht b hb)
  have hc' := hc b hb
  omega

-- Any finite countable-prefix diagonal that chooses a scale with both
-- certificate and actual witness below the representation cutoff conflicts.
theorem represented_diagonal {F C W : Type}
    (neg : F → C → Prop) (valid : F → W → Prop)
    (repC : C → Prop) (repW : W → Prop)
    (sound : ∀ f c w, repC c → repW w → neg f c → valid f w → False)
    (f : Nat → F) (c : Nat → C) (w : Nat → W)
    (j : Nat) (hc : repC (c j)) (hw : repW (w j))
    (hn : neg (f j) (c j)) (hv : valid (f j) (w j)) : False :=
  sound (f j) (c j) (w j) hc hw hn hv

theorem size_gap (n k d : Nat) (hk : 0 < k) (hd : n < d * k) :
    n / k < d := (Nat.div_lt_iff_lt_mul hk).2 hd

-- Elementary existential counterexample transfer: if H has a
-- conflicting certificate/witness pair and M reflects these existential
-- statements, the same parameter checker cannot be sound in M.
theorem reflect_conflict {F C W : Type}
    (rF : F → Prop) (rC : C → Prop) (rW : W → Prop)
    (neg : F → C → Prop) (valid : F → W → Prop)
    (reflect : (∃ f c w, neg f c ∧ valid f w) →
      ∃ f c w, rF f ∧ rC c ∧ rW w ∧ neg f c ∧ valid f w)
    (conflict : ∃ f c w, neg f c ∧ valid f w)
    (sound : ∀ f c w, rF f → rC c → rW w → neg f c → valid f w → False) : False := by
  obtain ⟨f,c,w,hf,hc,hw,hn,hv⟩ := reflect conflict
  exact sound f c w hf hc hw hn hv

#print axioms diagonal_conflict
#print axioms short_source_no_reduction
#print axioms no_common_anchor
#print axioms represented_diagonal
#print axioms size_gap
#print axioms reflect_conflict
end Cycle1175
