import Std
namespace TwoSigns3185
/-- Exact existence abstraction for a real timely fixed sign:
YES has a passing record iff some true Val witness; NO iff
the submitted challenge is invalid. Physical implementation external. -/
def PassExists {W : Type} (Val : W → Prop) (yes : Bool) (w : W) : Prop :=
  if yes then ∃ a,Val a else ¬ Val w

theorem restricted_false {W : Type} [Nonempty W] (Val : W → Prop) :
    ∃ b w, ¬ PassExists Val b w := by
  classical
  by_cases h : ∃ a,Val a
  · obtain ⟨a,ha⟩:=h
    exact ⟨false,a,by simpa [PassExists] using ha⟩
  · exact ⟨true,Classical.choice ‹Nonempty W›,by simpa [PassExists] using h⟩

theorem choose_sign_decides {W : Type} (Val : W → Prop)
    (b : Bool) (w : W) (h : ¬PassExists Val b w) :
    b=false ↔ ∃ a,Val a := by
  classical
  cases b with
  | false =>
    have hw : Val w := Classical.byContradiction (by simpa [PassExists] using h)
    simp [show ∃ a,Val a from ⟨w,hw⟩]
  | true =>
    have hn : ¬ ∃ a,Val a := fun q => h (by simpa [PassExists] using q)
    simp [hn]

theorem winning_NO_witness {W : Type} (Val : W → Prop)
    (w : W) (h : ¬PassExists Val false w) : Val w := by
  classical
  exact Classical.byContradiction (by simpa [PassExists] using h)

theorem winning_YES_unsat {W : Type} (Val : W → Prop)
    (w : W) (h : ¬PassExists Val true w) : ¬∃ a,Val a := by
  simpa [PassExists] using h

/-- A uniform winning branch function solves the original family;
only abstract logical core, not EF strategy extraction itself. -/
theorem strategies_decide {F W : Type} (Val : F → W → Prop)
    (b : F → Bool) (w : F → W)
    (win : ∀ f,¬PassExists (Val f) (b f) (w f)) :
    ∀ f,b f=false ↔ ∃ a,Val f a := by
  intro f
  exact choose_sign_decides (Val f) (b f) (w f) (win f)

/-- If the first physical YES record passes its separate assignment is
    a genuine witness. Reuse that literal witness as NO challenge:
    two rounds defeat every formula, without computing SAT from input. -/
theorem two_round_certificate {W : Type} (Val : W → Prop) (a : W)
    (firstPass : Prop) (h : firstPass → Val a) :
    ¬ (firstPass ∧ PassExists Val false a) := by
  rintro ⟨hp,hn⟩
  exact (show ¬Val a from by simpa [PassExists] using hn) (h hp)

/-- Restricting a universal's available challenges weakens the
challenger. A full false QBF need not have false restricted QBF. -/
theorem restriction_counterexample :
    (¬∀ b : Bool, b=true) ∧ (∀ b : Bool,b=true → b=true) := by decide

#print axioms restricted_false
#print axioms choose_sign_decides
#print axioms winning_NO_witness
#print axioms winning_YES_unsat
#print axioms strategies_decide
#print axioms two_round_certificate
#print axioms restriction_counterexample
end TwoSigns3185
