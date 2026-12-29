import Std

namespace ATG.C2415

-- A residual verdict is sound against every represented raw witness
-- if the original fixed checker is globally compatible and lift is actual.
theorem residual_safe
    {Raw Witness Cert : Type}
    (val : Raw → Witness → Prop) (accept : Raw → Cert → Prop)
    (safe : ∀ f c w, accept f c → val f w → False)
    (f res : Raw) (c : Cert) (lift : Witness → Witness)
    (soundLift : ∀ w, val f w → val res (lift w))
    (hc : accept res c) : ¬ ∃ w, val f w := by
  rintro ⟨w, hw⟩
  exact safe res c (lift w) hc (soundLift w hw)

theorem exact_pack
    {Row Witness : Type}
    (mark : Row → Prop) (val : Row → Witness → Prop)
    (w : Row → Witness)
    (positive : ∀ j, mark j → val j (w j))
    (negative : ∀ j, ¬mark j → ∀ x, ¬val j x) :
    ∀ j, mark j ↔ ∃ x, val j x := by
  intro j
  constructor
  · intro h; exact ⟨w j, positive j h⟩
  · rintro ⟨x,hx⟩
    by_cases hm : mark j
    · exact hm
    · exact False.elim (negative j hm x hx)

-- The finite advice menu picks an actual conflicting witness, so universal
-- safety about this selected witness forbids every menu conflict.
theorem advice_conflict
    {Advice Raw Witness Cert : Type}
    (f : Advice → Raw) (c : Advice → Cert) (w : Advice → Witness)
    (accept : Raw → Cert → Prop) (val : Raw → Witness → Prop)
    (selected : Witness)
    (selector : (∃ a, accept (f a) (c a) ∧ val (f a) (w a)) →
       ∃ a, accept (f a) (c a) ∧ selected = w a ∧ val (f a) (w a))
    (safe : ∀ f c, accept f c → ¬val f selected) :
    ¬ ∃ a, accept (f a) (c a) ∧ val (f a) (w a) := by
  intro h
  obtain ⟨a, ha, he, hv⟩ := selector h
  exact safe (f a) (c a) ha (he ▸ hv)

theorem portfolio
    {Row Cert : Type}
    (valid : Row → Cert → Prop) (choices : List (Row → Cert))
    (covered : ∀ j, ∃ q ∈ choices, valid j (q j)) :
    ∀ j, ∃ c, valid j c := by
  intro j
  obtain ⟨q, _, hq⟩ := covered j
  exact ⟨q j, hq⟩

theorem boundary_contradiction
    {Index : Type}
    (truth : Index → Prop) (a b : Index)
    (pre : Index → Index)
    (hbase : truth a) (hnot : ¬truth b)
    (boundary : truth a → ¬truth b → ∃ i, truth (pre i) ∧ ¬truth i)
    (step : ∀ i, truth (pre i) → truth i) : False := by
  obtain ⟨i,hpre,hbad⟩ := boundary hbase hnot
  exact hbad (step i hpre)

-- Existential transfer for a locally correct compiled NP verifier;
-- lower-level bounded correctness enters as an explicit interface.
theorem bounded_exists_transfer
    {Input Cert : Type} (ambient hull : Input → Prop)
    (check : Input → Cert → Prop)
    (verify : ∀ y, ambient y ↔ ∃ c, check y c)
    (strictTransfer : (∃ y, ambient y) → ∃ y c, check y c)
    (IH : ∀ y, hull y ↔ ambient y) :
    (∃ y, hull y) ↔ ∃ y, ambient y := by
  constructor
  · rintro ⟨y,hy⟩; exact ⟨y,(IH y).mp hy⟩
  · intro h
    obtain ⟨y,c,hc⟩ := strictTransfer h
    exact ⟨y,(IH y).mpr ((verify y).mpr ⟨c,hc⟩)⟩

#print axioms residual_safe
#print axioms exact_pack
#print axioms advice_conflict
#print axioms portfolio
#print axioms boundary_contradiction
#print axioms bounded_exists_transfer
end ATG.C2415
