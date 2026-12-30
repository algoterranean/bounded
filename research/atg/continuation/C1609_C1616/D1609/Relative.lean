import Std
namespace ATG.PaperII.Relative1609
/-- A uniform protected target is omitted whenever both anchor and
bounded proof-search branch are omitted. -/
theorem protection {A C : Prop} (ha : ¬A) (hc : ¬C) : ¬(A∨C) := by
  intro h;cases h with | inl h=>exact ha h | inr h=>exact hc h

/-- Pointwise checked witness transport is sound relative to target
omission, not an absolute negative certificate. -/
theorem relative_sound {F B : Type} (ValF : F → Prop) (ValB : B → Prop)
    (T : F → B) (sound : ∀ w, ValF w → ValB (T w))
    (omitted : ¬∃ b,ValB b) : ¬∃ w,ValF w := by
  rintro ⟨w,hw⟩
  exact omitted ⟨T w,sound w hw⟩

/-- A finite actual enumeration/certificate disjunction cannot coexist
with omission of both a verifying witness and refutation. -/
theorem fuel_barrier (Witness Proof : Prop)
    (complete : Witness ∨ Proof) (noWitness : ¬Witness) : Proof :=
  complete.resolve_left noWitness

/-- A passed prefix needs only its per-key certified response, not
global decidability of all model keys. -/
theorem local_replay {I : Type} (Q : I → Prop) (Certified : I → Prop)
    (cover : ∀ i, Certified i) (pass : ∀ i,Certified i → Q i) :
    ∀ i,Q i := fun i=>pass i (cover i)

#print axioms protection
#print axioms relative_sound
#print axioms fuel_barrier
end ATG.PaperII.Relative1609
