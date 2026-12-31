import Std
namespace R3637

/-- Abstract promise-only and full-totality formulations, with fixed E,D
and the same physical trace relation at each input. -/
def Promise (mark : α → Prop) (R0 R1 : α → β → Prop)
    (T0 T1 : α → γ → Prop) : Prop :=
  ∀ x w, mark x → ∃ z, (R0 x w → T0 x z) ∧ (R1 x w → T1 x z)

def Full (mark : α → Prop) (R0 R1 : α → β → Prop)
    (T0 T1 : α → γ → Prop) : Prop :=
  ∀ x w, mark x → ∃ z, (T0 x z ∨ T1 x z) ∧
    (R0 x w → T0 x z) ∧ (R1 x w → T1 x z)

/-- Genuine membership coverage makes the two formulas equivalent.
This is NOT derived from standard disjointness or standard totality. -/
theorem covered_full {mark : α → Prop} {R0 R1 : α → β → Prop}
    {T0 T1 : α → γ → Prop}
    (hd : ∀ x w u, ¬ (R0 x w ∧ R1 x u))
    (hc : ∀ x, mark x → ∃ w, R0 x w ∨ R1 x w)
    (hp : Promise mark R0 R1 T0 T1) : Full mark R0 R1 T0 T1 := by
  intro x w hm
  obtain ⟨u,hu⟩ := hc x hm
  obtain ⟨z,h0,h1⟩ := hp x u hm
  rcases hu with hu | hu
  · exact ⟨z,Or.inl (h0 hu),fun _ => h0 hu,fun h => False.elim (hd x u w ⟨hu,h⟩)⟩
  · exact ⟨z,Or.inr (h1 hu),fun h => False.elim (hd x w u ⟨h,hu⟩),fun _ => h1 hu⟩

theorem full_promise {mark : α → Prop} {R0 R1 : α → β → Prop}
    {T0 T1 : α → γ → Prop} (h : Full mark R0 R1 T0 T1) :
    Promise mark R0 R1 T0 T1 := by
  intro x w hm
  obtain ⟨z,_,h0,h1⟩ := h x w hm
  exact ⟨z,h0,h1⟩

end R3637
#print axioms R3637.covered_full
#print axioms R3637.full_promise
