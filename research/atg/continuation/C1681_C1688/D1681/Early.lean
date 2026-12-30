import Std
namespace ATG.PaperII.Early1681
/-- Relative transport can be safe at SAT inputs only with actual
assignment-or-proof target omission, regardless of inner proof system. -/
theorem relative_safe {F A P : Type} (vF : F → Prop)
    (vA : A → Prop) (proof : P → Prop)
    (transport : ∀ w,vF w → (∃ a,vA a) ∨ (∃ p,proof p))
    (negA : ¬∃ a,vA a) (noProof : ¬∃ p,proof p) :
    ¬∃ w,vF w := by
  rintro ⟨w,hw⟩
  rcases transport w hw with ha|hp
  · exact negA ha
  · exact noProof hp
/-- A known winning suffix can be guarded by actual first Q; dropping
that first obligation need not preserve the winning disjunction. -/
theorem guarded_padding (q : Bool) (suffix : Prop)
    (winning : q=true → ¬suffix) : ¬(q=true ∧ suffix) := by
  rintro ⟨hq,hs⟩
  exact winning hq hs
theorem initial_failure {W : Type} (V : W → Prop)
    (negative : ∀ w, ¬V w) :
    ∀ w, ¬V w := negative
theorem union_sound {X I : Type} (Neg : X → Prop)
    (CodeNo : X → Prop) (Cert : I → X → Prop)
    (codeSound : ∀ x,CodeNo x → Neg x)
    (certSound : ∀ j x,Cert j x → Neg x) :
    ∀ x,CodeNo x ∨ (∃ j,Cert j x) → Neg x := by
  intro x h
  rcases h with hc|⟨j,hj⟩
  · exact codeSound x hc
  · exact certSound j x hj
#print axioms relative_safe
#print axioms guarded_padding
#print axioms initial_failure
#print axioms union_sound
end ATG.PaperII.Early1681
