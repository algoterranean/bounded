/-!
# Relative collision lemma (L1014/E1013, abstract represented-witness layer)

This is conditional: types below are represented words and the maps are
the actual witness transformations already available on intersected guards.
No claim about existence of the old principal ideal, a hard SAT anchor, a
finite-parameter hull, or the native proof theory is part of this module.
In particular, the collision-to-anchor map is a hypothesis supplied by the
outside-ideal reduction, NOT derived from absence of a collision.
-/

namespace AnchorCollision

universe u v w c

structure Projected {Z : Type u} {W : Type v}
    (R : Z → Prop) (F : Z → W → Prop) where
  core : Z
  word : W
  validCore : R core
  validWord : F core word

structure Collision {Z : Type u} (R : Z → Prop) where
  left : Z
  right : Z
  validLeft : R left
  validRight : R right
  distinct : left ≠ right

/-- Actual pair extraction: a represented collision provides a valid
    alternative to any current valid core. -/
theorem collision_has_alternative {Z : Type u} [DecidableEq Z]
    {R : Z → Prop} (z : Z) (_hz : R z) (pair : Collision R) :
    ∃ z' : Z, R z' ∧ z' ≠ z := by
  by_cases h : pair.left = z
  · refine ⟨pair.right, pair.validRight, ?_⟩
    intro h'
    exact pair.distinct (h.trans h'.symm)
  · exact ⟨pair.left, pair.validLeft, h⟩

/-- If an actual valid collision, combined with the represented C witness,
    gives an anchor witness, absence of anchor witnesses implies RELATIVE
    uniqueness of every represented valid core. -/
theorem relative_unique {Z : Type u} {WA : Type w} {WC : Type c}
    [DecidableEq Z] {R : Z → Prop} {A : WA → Prop} {C : WC → Prop}
    (z : Z) (hz : R z) (cw : WC) (hc : C cw)
    (absent : ∀ aw : WA, ¬ A aw)
    (collisionToA : Collision R → {w : WC // C w} → {w : WA // A w})
    (z' : Z) (hz' : R z') :
    z' = z := by
  by_cases he : z' = z
  · exact he
  · let pair : Collision R := ⟨z', z, hz', hz, he⟩
    let aw := collisionToA pair ⟨cw, hc⟩
    exact False.elim (absent aw.val aw.property)

/-- Positive projection branch: the given actual B_R/old ideal map supplies
    a projected verifying core and word. Collision exclusion forces the
    projected core to equal the CURRENT core, so the word verifies F. -/
theorem relative_positive {Z : Type u} {W : Type v} {WA : Type w}
    {WC : Type c} [DecidableEq Z]
    {R : Z → Prop} {F : Z → W → Prop} {A : WA → Prop} {C : WC → Prop}
    (z : Z) (hz : R z) (cw : WC) (hc : C cw)
    (absent : ∀ aw : WA, ¬ A aw)
    (collisionToA : Collision R → {w : WC // C w} → {w : WA // A w})
    (BtoProjection : {z : Z // R z} → Projected R F) :
    ∃ w : W, F z w := by
  let h := BtoProjection ⟨z, hz⟩
  have eq : h.core = z :=
    relative_unique z hz cw hc absent collisionToA h.core h.validCore
  exact ⟨h.word, eq ▸ h.validWord⟩

/-- Negative projection branch: any actual current verifying word packs with
    the actual current core to give the existential projection, and the
    supplied old join reduction with C gives an anchor witness. -/
def relative_negativeMap {Z : Type u} {W : Type v} {WA : Type w}
    {WC : Type c}
    {R : Z → Prop} {F : Z → W → Prop} {A : WA → Prop} {C : WC → Prop}
    (z : Z) (hz : R z) (cw : WC) (hc : C cw)
    (projectionAndCtoA : Projected R F → {w : WC // C w} → {w : WA // A w})
    (fw : {w : W // F z w}) : {w : WA // A w} :=
  projectionAndCtoA ⟨z, fw.val, hz, fw.property⟩ ⟨cw, hc⟩

theorem relative_negative {Z : Type u} {W : Type v} {WA : Type w}
    {WC : Type c}
    {R : Z → Prop} {F : Z → W → Prop} {A : WA → Prop} {C : WC → Prop}
    (z : Z) (hz : R z) (cw : WC) (hc : C cw)
    (projectionAndCtoA : Projected R F → {w : WC // C w} → {w : WA // A w})
    (absent : ∀ aw : WA, ¬ A aw) :
    ¬ ∃ w : W, F z w := by
  intro ex
  obtain ⟨fw, hf⟩ := ex
  let aw := relative_negativeMap z hz cw hc projectionAndCtoA ⟨fw, hf⟩
  exact absent aw.val aw.property

#print axioms collision_has_alternative
#print axioms relative_unique
#print axioms relative_positive
#print axioms relative_negativeMap
#print axioms relative_negative

end AnchorCollision
