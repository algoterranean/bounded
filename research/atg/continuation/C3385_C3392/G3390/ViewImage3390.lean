import Mathlib.Data.Finset.Card
namespace ViewImage3390
open Finset
variable {V W F : Type} [DecidableEq V]

/-- A supplied list/set of genuine distinct views at the exact image cardinality
    determines the whole view image, without recovering any chosen witness. -/
theorem exactImage (image offered : Finset V)
    (hsub: offered ⊆ image) (hcard:offered.card=image.card) :
    offered=image := by
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard])

theorem minimumView (image offered : Finset V)
    (hsub:offered ⊆ image) (hcard:offered.card=image.card)
    (order:V→V→Prop) (v:V) (hv:v∈offered)
    (hmin:∀x∈offered,order v x):
    v ∈ image ∧ ∀x∈image,order v x := by
  rw [exactImage image offered hsub hcard] at hv hmin
  exact ⟨hv,hmin⟩

-- The projected reply may be short or long; an actual realizing witness
-- can be chosen as teacher data, and is not an input to the simulator.
theorem teacherView (valid:W→Prop) (view:W→V) (image:Finset V)
    (himage:∀v,v∈image↔∃w,valid w∧view w=v)
    (v:V)(hv:v∈image):
    ∃w,valid w∧view w=v := (himage v).mp hv

theorem factorPreserves {P Q : Type} (view:P→V) (next:V→Q)
    (p p':P) (h:view p=view p') :
    next (view p)=next (view p') := congrArg next h

def firstMatch [DecidableEq F] (truth:F→Bool) (f:F) : List F→Bool
  | [] => false
  | q::qs => if q=f then truth q else firstMatch truth f qs

theorem anyVisitCorrect [DecidableEq F] (truth:F→Bool) (f:F)
    (qs:List F) (h:f∈qs): firstMatch truth f qs=truth f := by
  induction qs with
  | nil => simp at h
  | cons q qs ih =>
    by_cases he:q=f
    · simp [firstMatch,he]
    · have hm:f∈qs:=by simpa [List.mem_cons,Ne.symm he] using h
      simp [firstMatch,he,ih hm]

theorem repeatedCorrect [DecidableEq F] (truth:F→Bool) (f:F)
    (pre post:List F) :
    firstMatch truth f (pre++[f]++post)=truth f := by
  apply anyVisitCorrect
  simp

#print axioms exactImage
#print axioms minimumView
#print axioms teacherView
#print axioms factorPreserves
#print axioms anyVisitCorrect
#print axioms repeatedCorrect
end ViewImage3390
