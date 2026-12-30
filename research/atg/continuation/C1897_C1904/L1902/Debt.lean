import Std
namespace L1902

/-- An old negative record on an actual reification of a demanded record
    permanently blocks that demand in any safe q-preserving extension. -/
theorem reified_demand_block {D W : Type} (Demand : D → Prop) (Val : W → Prop)
    (lift : ∀ d, Demand d → ∃ w, Val w)
    (safe : ∀ w, ¬ Val w) :
    ¬ ∃ d, Demand d := by
  intro h
  rcases h with ⟨d,hd⟩
  rcases lift d hd with ⟨w,hw⟩
  exact safe w hw

/-- Reifying the capped negative rail blocks NEG, and an actual contradiction
    cannot take the positive MIN rail either. -/
theorem contradiction_cannot_settle {D W A : Type}
    (Neg : D → Prop) (RVal : W → Prop) (Pos : A → Prop)
    (lift : ∀ d, Neg d → ∃ w, RVal w)
    (hprot : ∀ w, ¬ RVal w) (contradiction : ∀ a, ¬ Pos a)
    (d : D) (a : A) :
    ¬ (Neg d ∨ Pos a) := by
  intro h
  cases h with
  | inl hneg =>
    rcases lift d hneg with ⟨w,hw⟩
    exact hprot w hw
  | inr hp => exact contradiction a hp

/-- Reifying a settled genuine demand yields a genuine positive record for
    the reification, so it can never be safely signed negative. -/
theorem settled_reification {D W : Type} (Demand : D → Prop) (Val : W → Prop)
    (lift : ∀ d, Demand d → ∃ w, Val w) (d : D) (hd : Demand d) :
    ∃ w, Val w := lift d hd

/-- Obstruction applies equally to an unrelated raw literal reached by an
    actual witness transport from the reified demand. -/
theorem indirect_debt {D W A : Type} (Demand : D → Prop)
    (Reified : W → Prop) (Protected : A → Prop)
    (lift : ∀ d, Demand d → ∃ w, Reified w)
    (proj : ∀ w, Reified w → ∃ a, Protected a)
    (safe : ∀ a, ¬ Protected a) :
    ¬ ∃ d, Demand d := by
  intro h
  rcases h with ⟨d,hd⟩
  rcases lift d hd with ⟨w,hw⟩
  rcases proj w hw with ⟨a,ha⟩
  exact safe a ha

/-- A genuine MIN demand is impossible when every positive witness has a
    represented smaller witness, even if arbitrary certificates are added. -/
theorem no_min {W C : Type} (Val : W → Prop) (lt : W → W → Prop)
    (Cmp : W → C → Prop)
    (down : ∀ w, Val w → ∃ z, Val z ∧ lt z w)
    (lift : ∀ w z, Val z → lt z w → ∃ c, Cmp w c)
    (w : W) (hw : Val w) :
    ¬ (∀ c, ¬ Cmp w c) := by
  intro h
  rcases down w hw with ⟨z,hz,hl⟩
  rcases lift w z hz hl with ⟨c,hc⟩
  exact h c hc

#print axioms reified_demand_block
#print axioms contradiction_cannot_settle
#print axioms settled_reification
#print axioms indirect_debt
#print axioms no_min
end L1902
