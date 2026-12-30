import Std
namespace A1901

theorem clauseTransport {α β : Type} (a : α → Bool) (m : β → α)
    (src : List α) (dst : List β)
    (cover : ∀ x, x ∈ src → ∃ y, y ∈ dst ∧ m y = x)
    (truth : ∃ x, x ∈ src ∧ a x = true) :
    ∃ y, y ∈ dst ∧ a (m y) = true := by
  obtain ⟨x,hx,htrue⟩ := truth
  obtain ⟨y,hy,hm⟩ := cover x hx
  exact ⟨y,hy,hm ▸ htrue⟩

theorem rejectedFirstDifference {α : Type} (negative : Nat → α → Prop)
    (branch selected : Nat) (w : α) (h : negative branch w) (earlier : branch < selected) :
    ∃ i, i < selected ∧ negative i w := ⟨branch, earlier, h⟩

theorem monotoneMax {α : Type} (le : α → α → Prop) (good : α → Prop)
    (mon : ∀ x y, le x y → good x → good y)
    (x max : α) (hx : le x max) (hneg : ¬ good max) : ¬ good x :=
  fun h => hneg (mon x max hx h)

theorem uniqueCompletion {α β : Type} (fields : α → β) (build : β → α)
    (w z : α) (hw : build (fields w) = w) (hz : build (fields z) = z)
    (h : fields w = fields z) : w = z := by rw [← hw, ← hz, h]

theorem chronology {α : Type} (ord : α → Nat) {a b c : α}
    (h₁ : ord c < ord b) (h₂ : ord b < ord a) : ord c < ord a := Nat.lt_trans h₁ h₂
#print axioms clauseTransport
#print axioms monotoneMax
#print axioms uniqueCompletion
end A1901
