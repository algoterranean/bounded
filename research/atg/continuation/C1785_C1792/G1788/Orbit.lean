import Lean
namespace G1788
theorem transport_law_pointwise {α β γ δ : Type}
    (encode : α → β) (mix : β → γ → β) (decode : β → δ)
    (u : γ) (w₁ w₂ : α) (h : mix (encode w₁) u = mix (encode w₂) u) :
    decode (mix (encode w₁) u) = decode (mix (encode w₂) u) := congrArg decode h

theorem mixer_cover {α β : Type} (label : α → β)
    (out : β → α) (b : α) (h : out (label b)=b) : ∃ c, out c=b :=
  ⟨label b,h⟩

theorem mismatch_hit {α : Type} (b b' : α → Bool)
    (h : ∃ i, b i ≠ b' i) : ∃ i, b' i ≠ b i := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, Ne.symm hi⟩

def toffoli (a b c : Bool) : Bool := xor c (a && b)

theorem toffoli_involution (a b c : Bool) : toffoli a b (toffoli a b c) = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem output_catalog_size {α β : Type} (out : β → α) (labels : List β) :
    (labels.map out).length = labels.length := List.length_map out
#print axioms transport_law_pointwise
#print axioms mixer_cover
#print axioms mismatch_hit
#print axioms toffoli_involution
#print axioms output_catalog_size
end G1788
