import Std
namespace A1764
theorem tag_descent (parent child : Nat) (h : child < parent)
    (issuerWidth : Nat) (hwidth : issuerWidth ≤ child) :
    issuerWidth < parent := by omega

theorem chain_width_bound (start : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ start) :
    ∀ x ∈ xs, x+1 ≤ start+1 := by
  intro x hx
  have := h x hx
  omega

theorem output_cap_uniform (t p f k : Nat)
    (cap : t ≤ (p+f+2)^k) :
    ¬ (p+f+2)^k < t := by omega

theorem compact_safe {F W S : Type} (full : Nat → F → S → Prop)
    (compact : Nat → F → S → Prop) (Val : F → W → Prop) (B : Nat)
    (rebuild : ∀ T f s, T≤B → compact T f s → full T f s)
    (safe : ∀ T f s w, full T f s → Val f w → False) :
    ∀ T f s w, T≤B → compact T f s → Val f w → False := by
  intro T f s w hb hc hw
  exact safe T f s w (rebuild T f s hb hc) hw

theorem window_coverage {F S : Type} (full : Nat → F → S → Prop)
    (compact : Nat → F → S → Prop) (B : Nat) (Neg : F → Prop)
    (coverage : ∀ f, Neg f → ∃ T s, T≤B ∧ full T f s)
    (project : ∀ T f s, full T f s → compact T f s) :
    ∀ f, Neg f → ∃ T s, T≤B ∧ compact T f s := by
  intro f hf
  obtain ⟨T,s,hT,hs⟩ := coverage f hf
  exact ⟨T,s,hT,project T f s hs⟩

end A1764
