import Std
namespace G1771
theorem noAmalgam {F T W : Type} (S : F → T → Prop)
    (Val : F → W → Prop) (f : F) (t : T) (w : W)
    (hs : S f t) (hv : Val f w)
    (safe : ∀ f t w, S f t → Val f w → False) : False :=
  safe f t w hs hv
theorem staysBelow (own current next : Nat) (hc : current < own)
    (hn : next < current) : next < own := Nat.lt_trans hn hc
theorem otherTarget {I : Type} (T : I → Nat) (i j : I) (current : Nat)
    (hc : current < T i) (hj : T j = current) : j ≠ i := by
  intro h; subst j; omega
theorem noWindowBound {F : Type} (Neg : F → Prop) (window : F → Prop)
    (Tag : F → Nat → Prop)
    (h : ∀ B, ∃ f, Neg f ∧ window f ∧ ∀ t, Tag f t → B < t) :
    ¬ ∃ B, ∀ f, Neg f → window f → ∃ t, Tag f t ∧ t ≤ B := by
  intro hB
  obtain ⟨B,hB⟩ := hB
  obtain ⟨f,hn,hw,hf⟩ := h B
  obtain ⟨t,ht,hbound⟩ := hB f hn hw
  exact (Nat.not_lt_of_ge hbound) (hf t ht)
theorem certificatePersistsNegative {F T W : Type}
    (S : F → T → Prop) (Val : F → W → Prop)
    (f : F) (t : T) (hs : S f t)
    (safe : ∀ f t w, S f t → Val f w → False) :
    ∀ w, ¬ Val f w := fun w hw => safe f t w hs hw
end G1771
#print axioms G1771.noAmalgam
#print axioms G1771.staysBelow
#print axioms G1771.otherTarget
#print axioms G1771.noWindowBound
#print axioms G1771.certificatePersistsNegative
