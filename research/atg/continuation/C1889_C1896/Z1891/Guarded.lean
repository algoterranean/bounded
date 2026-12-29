import Std
namespace Z1891
def MaskLE (a b : Nat → Bool) : Prop := ∀ i, a i = true → b i = true

/-- A negative monotone guard on the maximal availability envelope is
    negative on every nonexcluded selector vector. -/
theorem envelope_negative (B : (Nat → Bool) → Bool) (upper s : Nat → Bool)
    (mono : ∀ a b, MaskLE a b → B a = true → B b = true)
    (hle : MaskLE s upper) (hno : B upper = false) : B s ≠ true := by
  intro yes
  have h := mono s upper hle yes
  simp [hno] at h

/-- For a first-rejected-zero branch, any feasible earlier-prefix selector
    that is below its maximal envelope violates the recorded failure. -/
theorem rejected_prefix (B : (Nat → Bool) → Bool) (u z : Nat → Bool)
    (mono : ∀ a b, MaskLE a b → B a = true → B b = true)
    (hle : MaskLE z u) (hz : B z = true) (hr : B u = false) : False :=
  envelope_negative B u z mono hle hr hz

/-- Any selector not below the upper envelope selects a forbidden leaf. -/
theorem selected_excluded (s mask : Nat → Bool)
    (h : ¬ MaskLE s mask) : ∃ i, s i = true ∧ mask i = false := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro i hs
  cases e : mask i
  · exact False.elim (hn ⟨i,hs,e⟩)
  · rfl

/-- If equal selectors determine all physical record bytes, a strictly
    smaller actual record cannot keep the same selector. -/
theorem equal_selector_unique {W A : Type} (Val : W → Prop)
    (select : W → A) (unique : ∀ u v, Val u → Val v → select u = select v → u = v)
    (u v : W) (hu : Val u) (hv : Val v) (hne : u ≠ v) : select u ≠ select v := by
  intro e
  exact hne (unique u v hu hv e)

/-- Local soundness of an actual compositional mode by its base violation
    projector, without modifying the named base verifier. -/
theorem projected_safe {R F W : Type} (Check : F → R → Prop)
    (Val : F → W → Prop) (Base : F → R → Prop)
    (project : ∀ f r w, Check f r → Val f w → ∃ g c z, Base g c ∧ Val g z)
    (safe : ∀ g c z, Base g c → Val g z → False) :
    ∀ f r w, Check f r → Val f w → False := by
  intro f r w hc hw
  obtain ⟨g,c,z,hc',hz⟩ := project f r w hc hw
  exact safe g c z hc' hz

#print axioms envelope_negative
#print axioms rejected_prefix
#print axioms selected_excluded
#print axioms equal_selector_unique
#print axioms projected_safe
end Z1891
