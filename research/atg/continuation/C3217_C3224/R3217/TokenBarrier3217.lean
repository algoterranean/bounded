import Std
namespace ATG.TokenBarrier3217

/-- Total search branch cannot be invalid-key branch when model omits it. -/
theorem tagged_selector_forces_token
  {Q Z B : Type} (R : Q → Z → Prop) (Bad : Q → B → Prop)
  (q : Q) (s : Q → Sum Z B)
  (good : ∀ x, match s x with | .inl z => R x z | .inr b => Bad x b)
  (noBad : ∀ b, ¬ Bad q b) : ∃ z, R q z := by
  have h := good q
  cases e:s q with
  | inl z => rw [e] at h; exact ⟨z,h⟩
  | inr b => rw [e] at h; exact False.elim (noBad b h)

/-- A transfer of any accepted negative certificate to a known positive raw is impossible. -/
theorem rebind_impossible
  {Q F C W : Type} (Accept : Q → F → C → Prop) (Val : F → W → Prop)
  (q : Q) (fFalse fTrue : F)
  (w : W) (hTrue : Val fTrue w)
  (complete : ∃ c, Accept q fFalse c)
  (safe : ∀ f c w, Accept q f c → Val f w → False)
  (retag : C → C)
  (transport : ∀ c, Accept q fFalse c → Accept q fTrue (retag c)) :
  False := by
  rcases complete with ⟨c,hc⟩
  exact safe fTrue (retag c) w (transport c hc) hTrue

/-- No finite witness portfolio can be globally covering unless some chosen output works.
Constants can be included as candidates. -/
theorem no_cover_point
  {X W : Type} (R : X → W → Prop) (p : List (X → W))
  (not_cover : ¬ ∀ x, ∃ f ∈ p, R x (f x)) :
  ∃ x, ∀ f ∈ p, ¬ R x (f x) := by
  classical
  apply Classical.byContradiction; intro h
  apply not_cover
  intro x
  apply Classical.byContradiction; intro hx
  apply h
  exact ⟨x, fun f hf hr => hx ⟨f,hf,hr⟩⟩

/-- Omission persists when witnessed open statements reflect down. -/
theorem witness_omission_transfer {A B : Type} (i : A → B)
  (RA : A → A → Prop) (RB : B → B → Prop)
  (q : A) (reflect : (∃ b, RB (i q) b) → ∃ a, RA q a)
  (hOmit : ∀ a, ¬ RA q a) : ∀ b, ¬ RB (i q) b :=
  fun b hb => by
    rcases reflect ⟨b,hb⟩ with ⟨a,ha⟩
    exact hOmit a ha

#print axioms tagged_selector_forces_token
#print axioms rebind_impossible
#print axioms no_cover_point
#print axioms witness_omission_transfer
end ATG.TokenBarrier3217
