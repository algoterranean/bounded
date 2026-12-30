import Std
namespace ATG.Transition2964

-- Projected PC prefix menu preserves the *explicit output label*.
-- Horn completion can change hidden source realization, not that label.
theorem label_menu {R P L W : Type}
    (Rel : R → Prop) (proj : R → P) (lab : R → L)
    (target : R → W) (Val : W → Prop) (obs : W → L)
    (menu : List P) (complete : P → Option R)
    (cover : ∀ r, Rel r → proj r ∈ menu)
    (lift : ∀ r, Rel r → ∃ r', complete (proj r) = some r' ∧
      Rel r' ∧ proj r' = proj r)
    (labdetermined : ∀ x y, proj x = proj y → lab x = lab y)
    (sound : ∀ x, Rel x → Val (target x) ∧ obs (target x) = lab x)
    (r : R) (hr : Rel r) :
    ∃ p ∈ menu, ∃ r', complete p = some r' ∧
      Val (target r') ∧ obs (target r') = lab r := by
  obtain ⟨r',hc,hr',hp⟩ := lift r hr
  obtain ⟨hv,ho⟩ := sound r' hr'
  exact ⟨proj r,cover r hr,r',hc,hv,ho.trans (labdetermined r' r hp)⟩

-- Input representatives need not realize every output label; a genuine
-- relational witness bearing that label is sufficient for a YES mark.
theorem relational_transition {I J W L : Type}
    (Real : I → J → Prop) (obsIn : I → L) (obsOut : J → L)
    (keyVal : W → Prop) (outLabel : W → L)
    (generate : L → List W)
    (h : ∀ i j, Real i j → ∃ w ∈ generate (obsIn i),
      keyVal w ∧ outLabel w = obsOut j)
    (mark : L → Prop) (closed : ∀ a w, w ∈ generate a →
      keyVal w → mark (outLabel w))
    (i : I) (j : J) (hij : Real i j) : mark (obsOut j) := by
  obtain ⟨w,hw,hv,he⟩ := h i j hij
  rw [← he]
  exact closed _ _ hw hv

-- A sparse finite catalogue can contain a representative of each output
-- label even if a particular selected antecedent would produce only one.
theorem catalogue_cover {A B L : Type}
    (rel : A → B → Prop) (lab : B → L) (rep : List B)
    (h : ∀ a b, rel a b → ∃ b' ∈ rep, lab b' = lab b)
    (a : A) (b : B) (hb : rel a b) : lab b ∈ rep.map lab := by
  obtain ⟨b',hm,he⟩ := h a b hb
  exact List.mem_map.mpr ⟨b',hm,he⟩

#print axioms label_menu
#print axioms relational_transition
#print axioms catalogue_cover
end ATG.Transition2964
