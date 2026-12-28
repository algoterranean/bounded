import Init
namespace Z1453

def Pass (yes valid witness : Bool) : Prop := if yes then witness = true else valid = false

theorem earliest_match_has_no_predecessor
    (c : Nat → Nat) (i target : Nat)
    (hit : c i = target) (first : ∀ h, h < i → c h ≠ target) :
    ∀ h, h < i → c h ≠ c i := by
  intro h hh eq
  exact first h hh (eq.trans hit)

theorem no_match_no_recipe (matched : Bool) (calls : Prop)
    (rule : calls → matched = true) (h : matched = false) : ¬ calls := by
  intro hc
  have hm := rule hc
  rw [h] at hm
  contradiction

theorem fresh_upgrade (covered submitted later : Bool)
    (h : ¬ Pass (covered || submitted) later (covered || submitted)) :
    covered = false ∧ submitted = false ∧ later = true := by
  cases covered <;> cases submitted <;> cases later <;> simp_all [Pass]

theorem growth_injective {I L : Type} [LT I]
    (labels : I → L)
    (order : ∀ i j : I, i = j ∨ i < j ∨ j < i)
    (fresh : ∀ i j : I, i < j → labels i ≠ labels j) :
    ∀ i j, labels i = labels j → i = j := by
  intro i j eq
  rcases order i j with h|h|h
  · exact h
  · exact False.elim (fresh i j h eq)
  · exact False.elim (fresh j i h eq.symm)

theorem positive_transport {F W L : Type}
    (label : F → L) (valid : F → W → Prop)
    (lift : F → F → W → W)
    (sound : ∀ f g w, label f = label g → valid f w → valid g (lift f g w))
    (f g : F) (w : W) (h : label f = label g) (v : valid f w) :
    ∃ a, valid g a := ⟨lift f g w, sound f g w h v⟩

#print axioms earliest_match_has_no_predecessor
#print axioms no_match_no_recipe
#print axioms fresh_upgrade
#print axioms growth_injective
#print axioms positive_transport
end Z1453
