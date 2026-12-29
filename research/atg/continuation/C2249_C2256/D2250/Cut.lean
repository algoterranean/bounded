import Std
namespace D2250
-- Exact prefix/suffix residual state equivalences for every completion:
-- replace one outside representative, then the other. This preserves
-- the ENTIRE middle acceptance function, not just one witness.
theorem pair_replace {L M R : Type} (A : L → M → R → Prop)
    (l l' : L) (r r' : R)
    (hl : ∀ z v, A l z v ↔ A l' z v)
    (hr : ∀ u z, A u z r ↔ A u z r') :
    ∀ z, A l z r ↔ A l' z r' := by
  intro z
  exact (hl z r).trans (hr l' z)

theorem pair_bool_replace {L M R : Type} (A : L → M → R → Bool)
    (l l' : L) (r r' : R)
    (hl : ∀ z v, A l z v = A l' z v)
    (hr : ∀ u z, A u z r = A u z r') :
    ∀ z, A l z r = A l' z r' := by
  intro z
  exact (hl z r).trans (hr l' z)

def countGood {M : Type} (tapes : List M) (good : M → Bool) : Nat :=
    (tapes.filter good).length

theorem middle_mass_equal {L M R : Type} (A : L → M → R → Bool)
    (l l' : L) (r r' : R)
    (hl : ∀ z v, A l z v = A l' z v)
    (hr : ∀ u z, A u z r = A u z r') (tapes : List M) :
    countGood tapes (fun z => A l z r) =
    countGood tapes (fun z => A l' z r') := by
  have he : (fun z => A l z r) = (fun z => A l' z r') :=
    funext (pair_bool_replace A l l' r r' hl hr)
  rw [he]

-- The middle linear syndrome target is invariant under replacement
-- with representatives of the same outside syndrome.
theorem xor_middle_target (c p p' r r' : Bool)
    (hp:p=p') (hr:r=r') : (c ^^ p ^^ r)=(c ^^ p' ^^ r') := by
  rw [hp,hr]

theorem middle_rank_budget (j k h : Nat) (hp:j≤h) (hr:k≤h) :
    2^j*2^k≤2^(h+h) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hp)
    (Nat.pow_le_pow_right (by decide) hr)

theorem pair_tape_cover {F C T W : Type}
    (Val:F→W→Prop) (Decode:F→C→T→List W)
    (F0:F) (c:C) (t:T)
    (good : ∃ w ∈ Decode F0 c t, Val F0 w)
    (cols:List C) (hc:c∈cols) :
    ∃ c'∈cols, ∃ w∈Decode F0 c' t, Val F0 w := by
  exact ⟨c,hc,good⟩

theorem fixed_tape_advice {F C T W : Type}
    (Val:F→W→Prop) (Decode:F→C→T→List W)
    (cols:List C) (tapes:List T) (f:F)
    (cover : (∃ w,Val f w) →
      ∃ c∈cols, ∃ t∈tapes, ∃ w∈Decode f c t,Val f w) :
    (∃ c∈cols, ∃ t∈tapes, ∃ w∈Decode f c t,Val f w) ↔ ∃ w,Val f w := by
  constructor
  · rintro ⟨_,_,_,_,w,_,hw⟩
    exact ⟨w,hw⟩
  · exact cover

#print axioms pair_replace
#print axioms pair_bool_replace
#print axioms middle_mass_equal
#print axioms xor_middle_target
#print axioms middle_rank_budget
#print axioms pair_tape_cover
#print axioms fixed_tape_advice
end D2250
