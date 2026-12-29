import Std
namespace G1972
theorem pastOverlap {X : Type} (P S Sw : X → Prop)
    (add : X → X → X) (f x p : X) (hS : S f)
    (hSw : ∀ u, Sw u → S u)
    (close : ∀ u v, S u → S v → S (add u v))
    (hx : Sw x) (hp : P p) (decomp : p = add x f) :
    P p ∧ S p := by
  exact ⟨hp,decomp ▸ close x f (hSw x hx) hS⟩
theorem localSplit {A : Type} (P S K : A → Prop) (add : A → A → A)
    (p s kp ks : A)
    (hp : P p) (hs : S s)
    (hkp : P kp) (hks : S ks)
    (pc : ∀ x y, P x → P y → P (add x y))
    (sc : ∀ x y, S x → S y → S (add x y))
    (equal : add p kp = add s ks) :
    P (add p kp) ∧ S (add p kp) :=
  ⟨pc p kp hp hkp,equal ▸ sc s ks hs hks⟩
theorem transitionCompatibility {X : Type} (I J : X → Prop)
    (old extension new : X → Bool) (h₁ : ∀ x, I x → old x = extension x)
    (h₂ : ∀ x, J x → extension x = new x) :
    ∀ x, I x ∧ J x → old x = new x :=
  fun x h => (h₁ x h.1).trans (h₂ x h.2)
theorem pinTransport {W : Type} (Val Pinned : W → Prop) (Accept : W → Prop)
    (sound : ∀ w, Accept w → Val w) (pinSound : ∀ w, Accept w → Pinned w)
    (w : W) (h : Accept w) : Val w ∧ Pinned w :=
  ⟨sound w h,pinSound w h⟩
theorem earlierAuth {W : Type} (Val Earlier Accept Clause Auth : W → Prop)
    (part : ∀ w, Accept w ∨ Clause w ∨ Auth w)
    (min : ∀ w, Earlier w → ¬ Accept w)
    (cl : ∀ w, Clause w → ¬ Val w)
    (w : W) (hv : Val w) (he : Earlier w) : Auth w := by
  rcases part w with ha|hc|ht
  · exact False.elim (min w he ha)
  · exact False.elim (cl w hc hv)
  · exact ht
#print axioms pastOverlap
#print axioms localSplit
#print axioms transitionCompatibility
#print axioms pinTransport
#print axioms earlierAuth
end G1972
