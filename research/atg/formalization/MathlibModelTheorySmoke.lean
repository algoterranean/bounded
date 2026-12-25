import Mathlib.ModelTheory.Satisfiability

/-! Import smoke plus one actual use of Mathlib compactness.
The syntax is Mathlib's single-sorted first-order language, not yet a tagged
translation of ATG's two-sorted grammar. No intended arithmetic model asserted.
-/

open FirstOrder
universe u v

#check Language.Ultraproduct.sentence_realize
#check Language.Theory.isSatisfiable_iff_isFinitelySatisfiable
#check Language.Theory.isSatisfiable_directed_union_iff
#print axioms Language.Ultraproduct.sentence_realize
#print axioms Language.Theory.isSatisfiable_iff_isFinitelySatisfiable

namespace ATG.MathlibModelTheory

theorem finite_stages_give_model {L : Language.{u,v}}
    (T : L.Theory) (h : ∀ S : Finset L.Sentence,
      (S : L.Theory) ⊆ T → Language.Theory.IsSatisfiable (S : L.Theory)) :
    T.IsSatisfiable :=
  Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr h

theorem nested_stages_give_model {L : Language.{u,v}}
    (T : ℕ → L.Theory) (nest : Monotone T)
    (h : ∀ i, (T i).IsSatisfiable) :
    Language.Theory.IsSatisfiable (⋃ i, T i) :=
  (Language.Theory.isSatisfiable_directed_union_iff nest.directed_le).mpr h

#print axioms finite_stages_give_model
#print axioms nested_stages_give_model
end ATG.MathlibModelTheory
