import Std
namespace R2785
-- The represented terminal race retains its first accepted certificate.
-- Internal soundness is sufficient; no ambient soundness premise.
theorem signed_race_correct (V N : Nat→Prop) (b : Bool)
    (hn : ∀ z, N z → ∀ a, ¬V a)
    (hret : if b then ∃ a, V a else ∃ z, N z) :
    b=true ↔ ∃ a,V a := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true,if_false] at *
    obtain ⟨z,hz⟩ := hret
    constructor
    · intro h;exact False.elim h
    · rintro ⟨a,ha⟩;exact hn z hz a ha
  | true => simpa using hret

theorem internally_complete_has_signed (V N : Nat→Prop)
    (hcomplete : (∀ a, ¬V a) → ∃ z,N z) :
    (∃ a,V a) ∨ (∃ z,N z) := by
  classical
  by_cases h : ∃ a,V a
  · exact Or.inl h
  · exact Or.inr (hcomplete (fun a ha=>h ⟨a,ha⟩))

-- If all accepted negatives are also ambient sound, an omitted
-- ambient satisfying witness prevents internal completeness.
theorem omitted_forces_ambient_unsound (V N : Nat→Prop)
    (VA : Nat→Prop) (hno : ∀ a, ¬V a) (hamb : ∃ a,VA a)
    (hcomplete : (∀ a,¬V a)→∃ z,N z) :
    ∃ z a, N z ∧ VA a := by
  obtain ⟨a,ha⟩ := hamb
  obtain ⟨z,hz⟩ := hcomplete hno
  exact ⟨z,a,hz,ha⟩

#print axioms signed_race_correct
#print axioms internally_complete_has_signed
#print axioms omitted_forces_ambient_unsound
end R2785
