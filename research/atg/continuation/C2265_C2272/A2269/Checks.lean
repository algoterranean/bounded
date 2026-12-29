import Std
namespace A2269
theorem completeness_total {F W P : Type} (sat : F → W → Prop) (cert : F → P → Prop)
 (complete : ∀ f, (¬ ∃ w, sat f w) → ∃ p, cert f p) :
 ∀ f, (∃ w, sat f w) ∨ (∃ p, cert f p) := by
 intro f
 classical
 by_cases h : ∃ w, sat f w
 · exact Or.inl h
 · exact Or.inr (complete f h)
theorem absolute_omit {F W P : Type} (inner outer : F → W → Prop)
 (cert : F → P → Prop) (safe : ∀ f p w, cert f p → outer f w → False)
 (f : F) (outside : ∃ w, outer f w) (inside : ¬ ∃ w, inner f w) :
 ¬ ((¬ ∃ w, inner f w) → ∃ p, cert f p) := by
 intro h
 obtain ⟨p,hp⟩ := h inside
 obtain ⟨w,hw⟩ := outside
 exact safe f p w hp hw
theorem certified_sound {E F W P : Type} (accepted : E → F → P → Prop)
 (proofOK : E → Prop) (sat : F → W → Prop)
 (safe : ∀ e f p w, proofOK e → accepted e f p → sat f w → False)
 (f : F) (h : ∃ w, sat f w) : ¬ ∃ e p, proofOK e ∧ accepted e f p := by
 intro hcert
 obtain ⟨e,p,he,hp⟩ := hcert
 obtain ⟨w,hw⟩ := h
 exact safe e f p w he hp hw
theorem bounded_to_unbounded {D F W P : Type} (bound : D → F → P → Prop)
 (sat : F → W → Prop) (cert : F → P → Prop)
 (h : ∃ d, ∀ f, (¬ ∃ w, sat f w) → ∃ p, bound d f p ∧ cert f p) :
 ∀ f, (¬ ∃ w, sat f w) → ∃ p, cert f p := by
 obtain ⟨d,hd⟩ := h
 intro f hf
 obtain ⟨p,_,hp⟩ := hd f hf
 exact ⟨p,hp⟩
theorem variable_code_weakening {E D F W P : Type} (proofOK : E → Prop)
 (bound : D → F → P → Prop) (sat : F → W → Prop) (cert : E → F → P → Prop)
 (h : ∃ e d, proofOK e ∧ ∀ f, (¬ ∃ w, sat f w) → ∃ p, bound d f p ∧ cert e f p) :
 ∀ f, (¬ ∃ w, sat f w) → ∃ e p, proofOK e ∧ cert e f p := by
 obtain ⟨e,d,he,hd⟩ := h
 intro f hf
 obtain ⟨p,_,hp⟩ := hd f hf
 exact ⟨e,p,he,hp⟩
theorem fixed_sound_from_counterexample {F W P : Type} (satS satM : F → W → Prop)
 (certS certM : F → P → Prop)
 (preserveSat : ∀ f w, satS f w → satM f w)
 (preserveCert : ∀ f p, certS f p → certM f p)
 (soundM : ∀ f p w, certM f p → satM f w → False) :
 ∀ f p w, certS f p → satS f w → False := by
 intro f p w hp hw
 exact soundM f p w (preserveCert f p hp) (preserveSat f w hw)
#print axioms completeness_total
#print axioms absolute_omit
#print axioms certified_sound
#print axioms bounded_to_unbounded
#print axioms variable_code_weakening
#print axioms fixed_sound_from_counterexample
inductive Code where
 | leaf : Nat → Code
 | both : Code → Code → Code
 | either : Code → Code → Code
def eval (leaf : Nat → Bool) : Code → Bool
 | .leaf i => leaf i
 | .both a b => eval leaf a && eval leaf b
 | .either a b => eval leaf a || eval leaf b
theorem grammar_sound (leaf : Nat → Bool) (sat : Prop)
 (hs : ∀ i, leaf i = true → ¬ sat) (c : Code) :
 eval leaf c = true → ¬ sat := by
 induction c with
 | leaf i => exact hs i
 | both a b ha hb =>
   intro h
   simp [eval] at h
   exact ha h.1
 | either a b ha hb =>
   intro h
   simp [eval] at h
   exact h.elim ha hb
#print axioms grammar_sound
end A2269
