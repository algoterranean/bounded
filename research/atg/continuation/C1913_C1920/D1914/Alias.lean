import Std
namespace D1914

theorem metadata_tautology (x tag : Bool) : x || (!x) || (if tag then x else !x) = true := by
  cases x <;> cases tag <;> decide

theorem padded_acceptance (core : Prop) (metadata : List Prop)
    (h : ∀ c ∈ metadata, c) :
    (core ∧ ∀ c ∈ metadata, c) ↔ core :=
  ⟨And.left, fun hc => ⟨hc,h⟩⟩

def history (step : σ → α → σ) (start : σ) : List α → List σ
  | [] => [start]
  | a::as => start :: history step (step start a) as

inductive PairSame (R : α → α → Prop) : List α → List α → Prop
  | nil : PairSame R [] []
  | cons {x y xs ys} : R x y → PairSame R xs ys → PairSame R (x::xs) (y::ys)

theorem wildcard_history (step : σ → α → σ) (start : σ)
    (a b : List α) (same : PairSame (fun x y => ∀ s, step s x = step s y) a b) :
    history step start a = history step start b := by
  induction same generalizing start with
  | nil => rfl
  | @cons x y xs ys h hrest ih =>
    simp [history, h start, ih]

theorem alias_witness_transport (val : α → β → Prop) (F G : α)
    (same : ∀ a, val F a ↔ val G a) (w : β) : val F w → val G w := (same w).mp

theorem not_arbitrary_semantic_merge : ¬ (∃ x : Bool, x = true ∧ x = false) := by
  intro h
  obtain ⟨x, h₁, h₂⟩ := h
  cases h₁.symm.trans h₂

#print axioms metadata_tautology
#print axioms padded_acceptance
#print axioms wildcard_history
#print axioms alias_witness_transport
#print axioms not_arbitrary_semantic_merge
end D1914
