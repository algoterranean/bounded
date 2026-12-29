import Std
namespace A2357

-- Actual polynomially enumerated neighborhood: a valid represented choice
-- is one member of the search list. This abstracts one fixed finite term.
theorem enumerated_transfer {A W : Type} (list : List A) (decode : A → W)
    (Rel : W → Prop) (a : A) (ha : a ∈ list) (h : Rel (decode a)) :
    ∃ a' ∈ list, Rel (decode a') := ⟨a,ha,h⟩

theorem old_negative_stable {A W : Type} (list : List A) (decode : A → W)
    (Valid : W → Prop) (noHit : ∀ a ∈ list, ¬Valid (decode a))
    (a : A) (ha : a∈list) : ¬Valid (decode a) :=
  noHit a ha

theorem finite_q_transfer {A F W Z : Type} (list : List A)
    (raw : A → F) (word : A → W) (reply : A → Z)
    (Q : F → W → Z → Prop) (a : A) (ha : a∈list)
    (actual : Q (raw a) (word a) (reply a)) :
    ∃ b ∈ list, Q (raw b) (word b) (reply b) := ⟨a,ha,actual⟩

theorem sound_mask_subset {C : Type} (T : Nat → Prop)
    (V : Nat → C → Prop) (sound : ∀ n c, V n c → T n)
    (L : Nat → List C) (n : Nat)
    (verified : ∃ c∈L n, V n c) : T n := by
  obtain ⟨c,_,h⟩ := verified
  exact sound n c h

-- The same physical NO can pass every old challenge and fail a new
-- represented genuine witness, despite omission of another anchor.
theorem no_flip {W : Type} (Valid old : W → Prop)
    (noneOld : ∀ w, old w → ¬Valid w) (newWitness : W)
    (newGood : Valid newWitness) :
    (∀ w, old w → ¬Valid w) ∧ ¬ (¬Valid newWitness) :=
  ⟨noneOld, fun h => h newGood⟩

theorem distinct_anchor {W : Type} (Near Far : W → Prop)
    (x : W) (near : Near x) (farOmit : ∀ w, ¬Far w) :
    Near x ∧ ¬Far x := ⟨near,farOmit x⟩

#print axioms enumerated_transfer
#print axioms old_negative_stable
#print axioms finite_q_transfer
#print axioms sound_mask_subset
#print axioms no_flip
#print axioms distinct_anchor
end A2357
