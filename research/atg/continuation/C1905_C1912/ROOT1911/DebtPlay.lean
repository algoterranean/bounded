import Std
namespace DebtPlay

/-- A genuine earlier demand response makes its concrete next demand
    permanently incompatible with the persistent signed joint debt. -/
theorem adaptive_block {D E : Type} (first : D → Prop) (next : D → E → Prop)
    (B : Prop) (lift : ∀ d e, first d → next d e → B)
    (negative : ¬ B) (d : D) (hd : first d) :
    ¬ ∃ e, next d e := by
  intro h
  obtain ⟨e,he⟩ := h
  exact negative (lift d e hd he)

theorem no_complete_chain {D E : Type} (first : D → Prop) (next : D → E → Prop)
    (B : Prop) (lift : ∀ d e, first d → next d e → B)
    (negative : ¬ B) :
    ¬ (∃ d, first d ∧ ∃ e, next d e) := by
  intro h
  obtain ⟨d,hd,e,he⟩ := h
  exact negative (lift d e hd he)

/-- Static old nonce roster independent of future selected nonce. -/
theorem fresh_key_avoids {A K : Type} (G : A → K)
    (inj : Function.Injective G) (old : List A) (r : A)
    (hf : r ∉ old) : G r ∉ old.map G := by
  intro h
  obtain ⟨x,hx,he⟩ := List.mem_map.mp h
  exact hf ((inj he) ▸ hx)

/-- Actual accepted paired records must use allowed targets. -/
theorem no_debt_of_allowed {A : Type} (firstKey : A → Prop)
    (Allowed : A → Prop) (nextKey : A → A)
    (blockedNext : ∀ a, firstKey a → ¬ Allowed (nextKey a)) :
    ¬ ∃ a, firstKey a ∧ Allowed (nextKey a) := by
  intro h
  obtain ⟨a,hf,hn⟩ := h
  exact blockedNext a hf hn

/-- A finite coherent response graph can be made a total choice function by
    selecting an existing outgoing edge when available, and a dummy else. -/
theorem coherent_extend {Q R : Type} (query : Nat → Q) (answer : Nat → R)
    (coherent : ∀ i j, query i = query j → answer i = answer j) (dummy : R) :
    ∃ h : Q → R, ∀ i, h (query i) = answer i := by
  classical
  let h : Q → R := fun q => if e : ∃ i, query i = q then answer (Classical.choose e) else dummy
  refine ⟨h, ?_⟩
  intro i
  simp only [h, dif_pos (show ∃ j, query j = query i from ⟨i,rfl⟩)]
  apply coherent
  exact Classical.choose_spec (show ∃ j, query j = query i from ⟨i,rfl⟩)

#print axioms adaptive_block
#print axioms no_complete_chain
#print axioms fresh_key_avoids
#print axioms no_debt_of_allowed
#print axioms coherent_extend
end DebtPlay
