import ChoiceHull
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Data.Set.Countable

namespace ATG.TwoSorted.ChoiceHull
open ATG.TwoSorted
noncomputable section

deriving instance Encodable for NTerm
deriving instance Encodable for Formula
deriving instance Encodable for Term

theorem numTerm_injective {M : Model} (G : Seeds M) (H : CompProperty M) :
    Function.Injective (nTerm G H) := by
  intro a b h
  have ha := nTerm_run G H a
  rw [h,nTerm_run] at ha
  exact Subtype.ext (Value.n.inj ha).symm

theorem strTerm_injective {M : Model} (G : Seeds M) (H : CompProperty M) :
    Function.Injective (sTerm G H) := by
  intro a b h
  have ha := sTerm_run G H a
  rw [h,sTerm_run] at ha
  exact Subtype.ext (Value.s.inj ha).symm

theorem hull_countable {M : Model} (G : Seeds M) (H : CompProperty M) :
    Countable (HNum G H) ∧ Countable (HStr G H) :=
  ⟨(numTerm_injective G H).countable,(strTerm_injective G H).countable⟩

#print axioms numTerm_injective
#print axioms strTerm_injective
#print axioms hull_countable
end
end ATG.TwoSorted.ChoiceHull
