import Std
namespace L1733
theorem guard_transport {F B C W : Type} (SAT : F → W → Prop)
    (Acc : F → C → Prop) (BadSAT : B → Prop)
    (f : F) (b : B) (c : C)
    (ok : Acc f c) (lift : ∀ w, SAT f w → Acc f c → BadSAT b)
    (negative : ¬ BadSAT b) : ¬ ∃ w, SAT f w := by
  rintro ⟨w,hw⟩
  exact negative (lift w hw ok)
theorem short_guard_forbidden {W : Type} (P : W → Prop) (len : W → Nat)
    (cap : Nat) (bad : ¬∃ w, P w ∧ len w ≤ cap)
    (shortProof : W → Prop) (transport : ∀ w,shortProof w → ∃ z,P z ∧ len z≤cap) :
    ¬∃ w,shortProof w := by
  rintro ⟨w,h⟩
  exact bad (transport w h)
theorem protected_transport {D : Type} (Bad : D → Prop)
    (Original : Prop) (short : ∀ d, Bad d → Original) (miss : ¬Original) :
    ¬∃ d, Bad d := by
  rintro ⟨d,hd⟩
  exact miss (short d hd)
theorem signed_then_positive {X : Type} (Q H : X) (Signed Witness : X → Prop)
    (qSigned : Signed Q) (hSigned : Signed H)
    (lift : Signed H → Witness Q) (safe : ∀ x, Signed x → ¬ Witness x) : False :=
  safe Q qSigned (lift hSigned)
#print axioms guard_transport
#print axioms short_guard_forbidden
#print axioms protected_transport
#print axioms signed_then_positive
end L1733
