import Std
namespace R1881

-- Direct guarded positive fallback, hidden branch omitted.
theorem uniqueFallback {W : Type} (hidden : W → Prop) (w0 : W)
    (val : Bool × W → Prop)
    (branch : ∀ b w, val (b,w) ↔ (b = false ∧ hidden w) ∨ (b = true ∧ w = w0))
    (hOmit : ∀ w, ¬hidden w) :
    val (true,w0) ∧ ∀ x, val x → x = (true,w0) := by
  refine ⟨(branch true w0).2 (Or.inr ⟨rfl,rfl⟩),?_⟩
  intro x hx
  rcases x with ⟨b,w⟩
  rcases (branch b w).1 hx with ⟨_,h⟩ | ⟨rfl,rfl⟩
  · exact False.elim (hOmit w h)
  · rfl

-- One issued negative message with a checked projection leaves old global safety intact.
theorem extendSafe {F W : Type} (val : F → W → Prop) (oldSigned : F → Prop)
    (newKey target : F) (project : W → W)
    (oldsafe : ∀ f, oldSigned f → ∀ w, ¬val f w)
    (targetOmit : ∀ w, ¬val target w)
    (transport : ∀ w, val newKey w → val target (project w))
    (_freshness : ∀ f, oldSigned f ∨ f = newKey → True) :
    ∀ f, oldSigned f ∨ f = newKey → ∀ w, ¬val f w := by
  intro f hf w hw
  rcases hf with hf | rfl
  · exact oldsafe f hf w hw
  · exact targetOmit (project w) (transport w hw)

-- Absent minimum cert because no issued token on exact minimum query.
theorem demandAbsent {W C : Type} (valid : W → Prop) (negative : C → Prop)
    (lessNeg : W → C → Prop) (w0 : W)
    (unique : ∀ w, valid w → w = w0)
    (noNeg : ∀ c, ¬negative c)
    (noMinNeg : ∀ c, ¬lessNeg w0 c) :
    ¬((∃ c, negative c) ∨ ∃ w c, valid w ∧ lessNeg w c) := by
  intro h
  rcases h with ⟨c,hc⟩ | ⟨w,c,hw,hc⟩
  · exact noNeg c hc
  · rw [unique w hw] at hc
    exact noMinNeg c hc

-- Finite good-event intersection: old joint diagram event larger than forbidden events.
theorem finiteAvoidance (total old bad : Nat) (_hOld : old ≤ total)
    (_hBad : bad ≤ total) (strict : bad < old) : 0 < old - bad := by omega

#print axioms uniqueFallback
#print axioms extendSafe
#print axioms demandAbsent
#print axioms finiteAvoidance
end R1881
