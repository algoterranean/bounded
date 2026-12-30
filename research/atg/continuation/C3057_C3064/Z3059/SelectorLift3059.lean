import Std
namespace ATG.C3059

-- A selector carries a partial injective map from base variables to lifted ones.
-- This proof needs only the functional half of compatibility.
def Decode {S X V : Type} (on : S → Prop) (maps : S → X → V → Prop)
    (value : V → Prop) (x : X) : Prop :=
  ∃ s v, on s ∧ maps s x v ∧ value v

theorem active_decode {S X V : Type}
    (on : S → Prop) (maps : S → X → V → Prop) (value : V → Prop)
    (compat : ∀ s t x v w, on s → on t → maps s x v → maps t x w → v = w)
    (s : S) (x : X) (v : V) (hs : on s) (hv : maps s x v) :
    Decode on maps value x ↔ value v := by
  constructor
  · intro h
    obtain ⟨t,w,ht,hw,ha⟩ := h
    have e := compat s t x v w hs ht hv hw
    exact e ▸ ha
  · intro h
    exact ⟨s,v,hs,hv,h⟩

def Lit (p : Prop) (positive : Bool) : Prop := if positive then p else ¬p

theorem active_literal {S X V : Type}
    (on : S → Prop) (maps : S → X → V → Prop) (value : V → Prop)
    (compat : ∀ s t x v w, on s → on t → maps s x v → maps t x w → v = w)
    (s : S) (x : X) (v : V) (hs : on s) (hv : maps s x v) (sign : Bool) :
    Lit (Decode on maps value x) sign ↔ Lit (value v) sign := by
  have e := active_decode on maps value compat s x v hs hv
  cases sign with
  | false => simp [Lit,e]
  | true => simp [Lit,e]

theorem selected_clause {S X V C : Type}
    (on : S → Prop) (maps : S → X → V → Prop) (value : V → Prop)
    (compat : ∀ s t x v w, on s → on t → maps s x v → maps t x w → v = w)
    (owns : S → C → Prop) (lits : C → X → Bool → Prop)
    (coverage : ∀ c, ∃ s, on s ∧ owns s c)
    (local_sat : ∀ s c, on s → owns s c →
      ∃ x b v, lits c x b ∧ maps s x v ∧ Lit (value v) b) :
    ∀ c, ∃ x b, lits c x b ∧ Lit (Decode on maps value x) b := by
  intro c
  obtain ⟨s,hs,hc⟩ := coverage c
  obtain ⟨x,b,v,hx,hv,hval⟩ := local_sat s c hs hc
  exact ⟨x,b,hx,(active_literal on maps value compat s x v hs hv b).mpr hval⟩

theorem lift_unsat {S X V C : Type}
    (on : S → Prop) (maps : S → X → V → Prop) (value : V → Prop)
    (compat : ∀ s t x v w, on s → on t → maps s x v → maps t x w → v = w)
    (owns : S → C → Prop) (lits : C → X → Bool → Prop)
    (coverage : ∀ c, ∃ s, on s ∧ owns s c)
    (local_sat : ∀ s c, on s → owns s c →
      ∃ x b v, lits c x b ∧ maps s x v ∧ Lit (value v) b)
    (base_unsat : ∀ assignment : X → Prop,
      ¬(∀ c, ∃ x b, lits c x b ∧ Lit (assignment x) b)) : False :=
  base_unsat _ (selected_clause on maps value compat owns lits coverage local_sat)

#print axioms active_decode
#print axioms active_literal
#print axioms selected_clause
#print axioms lift_unsat
end ATG.C3059
