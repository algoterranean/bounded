import Std
namespace ATG.StrictExpansion3023

-- Strict existential reflection in the same positive IO-US hull.
theorem totality_descends {H A W : Type} (incl : H → A)
    (R : A → W → Prop) (S : H → H → Prop)
    (reflect : ∀ x, (∃ w, R (incl x) w) → ∃ y, S x y)
    (total : ∀ x, ∃ w, R x w) : ∀ x, ∃ y, S x y :=
  fun x => reflect x (total (incl x))

-- A total single-valued NP graph can use a separate verifier certificate.
theorem unique_output_closure {H A Cert : Type} (incl : H → A)
    (f : A → A) (R : A → A → Cert → Prop)
    (total : ∀ x, ∃ c, R x (f x) c)
    (unique : ∀ x y c, R x y c → y = f x)
    (reflect : ∀ x : H, (∃ y c, R (incl x) y c) →
        ∃ h : H, ∃ c, R (incl x) (incl h) c) :
    ∀ x : H, ∃ h : H, incl h = f (incl x) := by
  intro x
  obtain ⟨c,hc⟩ := total (incl x)
  obtain ⟨h,c',hr⟩ := reflect x ⟨f (incl x),c,hc⟩
  exact ⟨h,unique _ _ _ hr⟩

inductive BForm (I : Type) where
  | atom (i : I)
  | not (p : BForm I)
  | and (p q : BForm I)
  | or (p q : BForm I)
def eval {I : Type} (v : I → Prop) : BForm I → Prop
  | .atom i => v i
  | .not p => ¬ eval v p
  | .and p q => eval v p ∧ eval v q
  | .or p q => eval v p ∨ eval v q
theorem boolean_agreement {I : Type} (a b : I → Prop)
    (agree : ∀ i, a i ↔ b i) : ∀ p, eval a p ↔ eval b p := by
  intro p
  induction p with
  | atom i => exact agree i
  | not p ih => exact not_congr ih
  | and p q hp hq => exact and_congr hp hq
  | or p q hp hq => exact or_congr hp hq

-- Dummy on invalid given certificates converts a true NP implication into TFNP.
theorem total_transfer {X W V : Type} (A : X → W → Prop) (B : X → V → Prop)
    (tot : ∀ x w, ∃ v, A x w → B x v) :
    ∀ x, (∃ w, A x w) → ∃ v, B x v := by
  intro x h
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv⟩ := tot x w
  exact ⟨v,hv hw⟩

-- If both polarities have NP certificates, a reflected boundary defeats false induction.
theorem two_polarity_induction {H W : Type}
    (P : H → Prop) (Pos Neg : H → W → Prop)
    (pos : ∀ x, (∃ w, Pos x w) ↔ P x)
    (neg : ∀ x, (∃ w, Neg x w) ↔ ¬ P x)
    (root last : H) (next : H → H)
    (boundary : P root → ¬ P last → ∃ x p n, Pos x p ∧ Neg (next x) n)
    (base : P root) (step : ∀ x, P x → P (next x)) : P last := by
  classical
  by_cases h : P last
  · exact h
  · obtain ⟨x,p,n,hp,hn⟩ := boundary base h
    exact False.elim ((neg _).mp ⟨n,hn⟩ (step x ((pos _).mp ⟨p,hp⟩)))

#print axioms totality_descends
#print axioms unique_output_closure
#print axioms boolean_agreement
#print axioms total_transfer
#print axioms two_polarity_induction
end ATG.StrictExpansion3023
