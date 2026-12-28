import Init
namespace Z1445

def Pass (yes valid supplied : Bool) : Prop := if yes then supplied = true else valid = false

def secondYes (known valid : Bool) : Bool := known || valid

theorem known_or_claim_pass (known valid : Bool) :
    Pass (secondYes known valid) valid (secondYes known valid) := by
  cases known <;> cases valid <;> simp [Pass,secondYes]

theorem real_upgrade_fresh (known oldValid newValid : Bool)
    (h : ¬ Pass (secondYes known oldValid) newValid (secondYes known oldValid)) :
    known = false ∧ oldValid = false ∧ newValid = true := by
  cases known <;> cases oldValid <;> cases newValid <;> simp_all [Pass,secondYes]

theorem archive_recipe_iff_match (archive : List Nat) (label : Nat)
    (callRecipe : Prop) (rule : callRecipe ↔ label ∈ archive) :
    label ∉ archive → ¬callRecipe := by
  intro h hr
  exact h (rule.mp hr)

theorem prefix_fresh_archive (archive : List Nat) (label : Nat)
    (h : label ∉ archive) : label ∈ label::archive ∧ label ∉ archive := by
  simp only [List.mem_cons,true_or,true_and]
  exact h

theorem positive_transport_excludes_negative {F W : Type}
    (c : F → Nat) (val : F → W → Prop) (transport : F → F → W → W)
    (sound : ∀ f g w, c f = c g → val f w → val g (transport f g w))
    (f g : F) (w : W) (hc : c f = c g) (hv : val f w) :
    ∃ a, val g a := ⟨transport f g w,sound f g w hc hv⟩

#print axioms known_or_claim_pass
#print axioms real_upgrade_fresh
#print axioms archive_recipe_iff_match
#print axioms prefix_fresh_archive
#print axioms positive_transport_excludes_negative
end Z1445
