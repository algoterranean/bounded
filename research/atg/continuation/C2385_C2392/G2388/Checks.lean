import Std
namespace G2388
-- Logical interfaces of actual-coordinate proof, not full source import.
theorem universalFromCoord {A I : Type} (U : (I → Prop) → Prop)
    (whole : U (fun _ => True))
    (mono : ∀ {p q : I → Prop}, (∀ i, p i → q i) → U p → U q)
    (rep : A → I → A) (Std Hull : A → Prop)
    (coord : ∀ a, Hull a ↔ U (fun i => Std (rep a i)))
    (truth : ∀ a, Std a) : ∀ a, Hull a := by
  intro a
  exact (coord a).mpr (mono (fun i _ => truth (rep a i)) whole)
theorem satisfiesUnion {F : Type} (H T U : F → Prop)
    (hT : ∀ x, T x → H x) (hU : ∀ x, U x → H x) :
    ∀ x, T x ∨ U x → H x := by
  intro x h
  exact h.elim (hT x) (hU x)
theorem satTransport {A B W V : Type} (K : A → B)
    (VA : A → W → Prop) (VB : B → V → Prop)
    (forward : A → W → V) (backward : A → V → W)
    (hf : ∀ x w, VA x w → VB (K x) (forward x w))
    (hb : ∀ x v, VB (K x) v → VA x (backward x v)) (x : A) :
    (∃ w, VA x w) ↔ ∃ v, VB (K x) v := by
  constructor
  · rintro ⟨w,hw⟩; exact ⟨forward x w,hf x w hw⟩
  · rintro ⟨v,hv⟩; exact ⟨backward x v,hb x v hv⟩
theorem negativeCompatible {W : Type} (V : W → Prop)
    (negative : ¬ ∃ w, V w) : ∀ w, ¬ V w :=
  fun w hw => negative ⟨w,hw⟩
theorem fixedGlobal {E D F W Z E' D' F' W' Z' : Type}
    (Q : E → D → F → W → Z → Prop)
    (R : E' → D' → F' → W' → Z' → Prop)
    (ec : E → E') (dc : E → D → D') (fc : F' → F)
    (wc : F' → W' → W) (zc : E → D → F' → W' → Z → Z')
    (bridge : ∀ e d f w z, Q e d (fc f) (wc f w) z →
       R (ec e) (dc e d) f w (zc e d f w z))
    (h : ∃ e d, ∀ f w, ∃ z, Q e d f w z) :
    ∃ e' d', ∀ f w, ∃ z', R e' d' f w z' := by
  obtain ⟨e,d,h⟩ := h
  refine ⟨ec e,dc e d,?_⟩
  intro f w
  obtain ⟨z,hz⟩ := h (fc f) (wc f w)
  exact ⟨zc e d f w z,bridge e d f w z hz⟩
theorem modelIndependence (ProofD ProofNotD StdD ModelD : Prop)
    (stdFalse : ¬ StdD) (modelTrue : ModelD)
    (soundPos : ProofD → StdD) (soundNeg : ProofNotD → ¬ ModelD) :
    ¬ ProofD ∧ ¬ ProofNotD :=
  ⟨fun p => stdFalse (soundPos p),fun p => soundNeg p modelTrue⟩
theorem oneDirection (A B : Prop) (oldPositive : A) (bridge : A → B) : B :=
  bridge oldPositive
#print axioms universalFromCoord
#print axioms satisfiesUnion
#print axioms satTransport
#print axioms negativeCompatible
#print axioms fixedGlobal
#print axioms modelIndependence
#print axioms oneDirection
end G2388
