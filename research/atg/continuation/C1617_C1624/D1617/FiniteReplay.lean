import Std
namespace ATG.PaperII.FiniteReplay1617
/-- A true negative lookup entry stays negative if the bad-entry search
key remains omitted. -/
theorem protected_table {I W : Type} (Neg : I → Prop)
    (Val : I → W → Prop) (omitted : ¬∃ i w,Neg i ∧ Val i w)
    (i : I) (h : Neg i) : ¬∃ w,Val i w := by
  rintro ⟨w,hw⟩
  exact omitted ⟨i,w,h,hw⟩

/-- The uniform relative target includes anchor witness, bounded proof,
or counterexample to a negative listed formula. -/
theorem target_omitted (A P B : Prop) (ha : ¬A) (hp : ¬P) (hb : ¬B) :
    ¬(A ∨ P ∨ B) := by
  intro h
  rcases h with h|h|h
  · exact ha h
  · exact hp h
  · exact hb h

/-- If a positive witness can be adjoined preserving each old certified
negative, every earlier open checker fact still holds by embedding. -/
theorem prefix_preserved {I : Type} (Qold Qnew : I → Prop)
    (h : ∀ i,Qold i → Qnew i) (oldPrefix : ∀ i,Qold i) :
    ∀ i,Qnew i := fun i=>h i (oldPrefix i)

/-- An actual parameter-specialized transport to omitted target forbids
the blocked YES witness. -/
theorem obstruction {W V : Type} (F : W → Prop) (T : V → Prop)
    (route : ∀ w,F w → ∃ v,T v) (omitted : ¬ ∃ v,T v) :
    ¬∃ w,F w := by
  rintro ⟨w,hw⟩
  exact omitted (route w hw)
#print axioms protected_table
#print axioms target_omitted
#print axioms obstruction
end ATG.PaperII.FiniteReplay1617
