import Std
namespace ATG.External2906
theorem classical_parameter (R : α → β → Prop) (z0 : α) (v0 : β) :
    ∃ flag : Bool, ∃ bad : α, ∀ x : α, ∀ y : β, ∃ v : β,
      (flag = false ∧ R x v) ∨ (flag = true ∧ ¬ R bad y) := by
  classical
  by_cases h : ∀ x, ∃ v, R x v
  · exact ⟨false, z0, fun x _ => (h x).elim fun v hv => ⟨v, Or.inl ⟨rfl,hv⟩⟩⟩
  · have hn : ∃ bad, ∀ y, ¬ R bad y := by
      apply Classical.byContradiction
      intro hc
      apply h
      intro x
      apply Classical.byContradiction
      intro hv
      exact hc ⟨x, fun y hy => hv ⟨y,hy⟩⟩
    exact hn.elim fun bad hbad => ⟨true,bad,fun _ y => ⟨v0,Or.inr ⟨rfl,hbad y⟩⟩⟩

theorem true_flag_impossible (R : α → β → Prop) (bad : α) (h : ∃ y, R bad y)
    (w : ∀ x y, ∃ v, (true = false ∧ R x v) ∨ (true = true ∧ ¬ R bad y)) : False := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨v,hv⟩ := w bad y
  rcases hv with hv|hv
  · exact Bool.noConfusion hv.1
  · exact hv.2 hy

theorem false_flag_total (R : α → β → Prop) (bad : α) (y0 : β)
    (h : ∀ x y, ∃ v, (false = false ∧ R x v) ∨ (false = true ∧ ¬ R bad y)) :
    ∀ x, ∃ v, R x v := by
  intro x
  obtain ⟨v,hv⟩ := h x y0
  rcases hv with hv|hv
  · exact ⟨v,hv.2⟩
  · exact Bool.noConfusion hv.1

-- Finite standard menu: soundness of each retained parameter ensures
-- a valid negative receipt never coexists with a satisfying witness.
theorem menu_decides (Val : α → β → Prop) (Neg : γ → α → β → Prop)
    (menu : List γ) (pick : α → Sum β (γ × β))
    (safe : ∀ p ∈ menu, ∀ f v c, Neg p f c → ¬ Val f v)
    (ok : ∀ f, match pick f with
        | .inl v => Val f v
        | .inr (p,c) => p ∈ menu ∧ Neg p f c) :
    ∀ f, (∃ v, Val f v) ↔ (match pick f with | .inl _ => True | .inr _ => False) := by
  intro f
  have hf := ok f
  cases h : pick f with
  | inl v =>
      rw [h] at hf
      simp
      exact ⟨v,hf⟩
  | inr pc =>
      obtain ⟨p,c⟩ := pc
      rw [h] at hf
      simp
      intro v hv
      exact safe p hf.1 f v c hf.2 hv

-- Preserved open-existential omissions obstruct every standard-named
-- sound parameter, even if a proposed exponent is allowed to be arbitrary.
theorem omitted_key_excludes (Val : α → β → Prop)
    (Neg : γ → α → β → Prop) (Cap : δ → α → β → Prop)
    (key : α) (p : γ) (u : δ)
    (noneV : ¬∃ v, Val key v) (noneN : ¬∃ c, Neg p key c)
    (complete : ∀ f, (¬∃ v, Val f v) → ∃ c, Neg p f c ∧ Cap u f c) :
    False := by
  obtain ⟨c,hc,_⟩ := complete key noneV
  exact noneN ⟨c,hc⟩

#print axioms classical_parameter
#print axioms true_flag_impossible
#print axioms false_flag_total
#print axioms menu_decides
#print axioms omitted_key_excludes
end ATG.External2906
