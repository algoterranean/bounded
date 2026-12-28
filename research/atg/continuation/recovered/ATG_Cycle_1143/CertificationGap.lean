import Std
namespace Cycle1143

/-- Standard proof verification plus an independent exceptional branch. -/
def Guarded {F P X : Type} (base : P → F → Prop)
    (R : X → Prop) (bad : F) : Sum P X → F → Prop
  | .inl p, f => base p f
  | .inr x, f => ¬ R x ∧ f = bad

theorem guard_no_new_outputs {F P X : Type} (base : P → F → Prop)
    (R : X → Prop) (bad : F) (H : ∀ x, R x) (f : F) :
    (∃ p, Guarded base R bad p f) ↔ (∃ p, base p f) := by
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | inl p => exact ⟨p,hp⟩
    | inr x => exact False.elim (hp.1 (H x))
  · rintro ⟨p,hp⟩
    exact ⟨.inl p,hp⟩

theorem guard_soundness_implies_H {F P X : Type} (base : P → F → Prop)
    (R : X → Prop) (truth : F → Prop) (bad : F) (hb : ¬ truth bad)
    (sound : ∀ p f, Guarded base R bad p f → truth f) :
    ∀ x, R x := by
  classical
  intro x
  by_cases hx : R x
  · exact hx
  · exact False.elim (hb (sound (.inr x) bad ⟨hx,rfl⟩))

theorem guard_sound_iff {F P X : Type} (base : P → F → Prop)
    (R : X → Prop) (truth : F → Prop) (bad : F) (hb : ¬ truth bad) :
    (∀ p f, Guarded base R bad p f → truth f) ↔
    ((∀ p f, base p f → truth f) ∧ (∀ x, R x)) := by
  constructor
  · intro h
    exact ⟨fun p f hp => h (.inl p) f hp, guard_soundness_implies_H base R truth bad hb h⟩
  · rintro ⟨hs,H⟩ p f hp
    cases p with
    | inl q => exact hs q f hp
    | inr x => exact False.elim (hp.1 (H x))

/-- Adding a certified uniform family as alternate proof witnesses. -/
def FamilyExt {F P : Type} (base : P → F → Prop) (family : Nat → F) :
    Sum P Nat → F → Prop
  | .inl p, f => base p f
  | .inr n, f => family n = f

theorem familyExt_sound_iff {F P : Type} (base : P → F → Prop)
    (family : Nat → F) (truth : F → Prop) :
    (∀ p f, FamilyExt base family p f → truth f) ↔
      ((∀ p f, base p f → truth f) ∧ ∀ n, truth (family n)) := by
  constructor
  · intro h
    exact ⟨fun p f hp => h (.inl p) f hp,
      fun n => h (.inr n) (family n) rfl⟩
  · rintro ⟨hb,hf⟩ p f hp
    cases p with
    | inl p => exact hb p f hp
    | inr n =>
      change family n = f at hp
      rw [← hp]
      exact hf n

theorem familyExt_old_proof {F P : Type} (base : P → F → Prop)
    (family : Nat → F) (p : P) (f : F) (h : base p f) :
    FamilyExt base family (.inl p) f := h

theorem familyExt_short_witness {F P : Type} (base : P → F → Prop)
    (family : Nat → F) (n : Nat) :
    FamilyExt base family (.inr n) (family n) := rfl

/-- Under the metatheoretic implications, the boundary is exact if the
    stronger theory proves the claim. Propositions here are proof-status
    atoms, not a formalized theory of syntax. -/
theorem exact_provability_boundary (Tproof FullProof Equal : Prop)
    (collapse : Tproof → Equal) (transport : Equal → FullProof → Tproof)
    (top : FullProof) : Tproof ↔ Equal := by
  exact ⟨collapse, fun h => transport h top⟩

theorem ordinary_EF_gap_obstruction (Dproof collapse SoundQ SimQ : Prop)
    (bridge : Dproof → collapse) (transport : collapse → SoundQ)
    (reflect : SoundQ → SimQ) (lower : ¬ SimQ) : ¬ Dproof := by
  intro h
  exact lower (reflect (transport (bridge h)))

end Cycle1143
