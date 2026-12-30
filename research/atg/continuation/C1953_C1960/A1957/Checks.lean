import Std
namespace A1957
theorem branchSafety {α ι : Type} (raw : α → Prop) (branch : ι → α → Prop)
    (root : ι → α → Prop) (cover : ∀ x, raw x → ∃ i, branch i x)
    (project : ∀ i x, raw x → branch i x → root i x)
    (omitRoot : ∀ i x, ¬ root i x) : ∀ x, ¬ raw x := by
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  exact omitRoot i x (project i x hx hi)
theorem selectorOrder (i r : Nat) (notGreater : i ≤ r) (notEqual : i ≠ r) : i < r := by omega
theorem supportBound (B listSize L support : Nat)
    (h : support ≤ 2^(B+1)*listSize)
    (hl : 2^(B+1)*listSize ≤ L) : support ≤ L := Nat.le_trans h hl
theorem nonceCases {α : Type} (R output : α) (valid fresh recover : Prop)
    (new : output ≠ R → valid → fresh)
    (old : output = R → valid → recover) (hv : valid) : fresh ∨ recover := by
  by_cases h : output = R
  · exact Or.inr (old h hv)
  · exact Or.inl (new h hv)
theorem projectorNoSignature {α : Type} (raw sealed : α → Prop)
    (project : ∀ x, raw x → sealed x) (omitRoot : ∀ x, ¬ sealed x) : ∀ x, ¬ raw x :=
  fun x hx => omitRoot x (project x hx)
#print axioms branchSafety
#print axioms supportBound
#print axioms nonceCases
end A1957
