import Std
namespace ATGRoot1767

theorem padded_width (f m : Nat) : f+24*m ≥ f := by omega

theorem lift_safety (sf sg accept : Prop) (lift : sf → sg)
    (safeG : accept → ¬sg) : accept → ¬sf :=
  fun a f => safeG a (lift f)

theorem reverse_coverage (sf sg accept : Prop) (restrict : sg → sf)
    (coverG : ¬sg → accept) : ¬sf → accept :=
  fun nf => coverG (fun g => nf (restrict g))

theorem materialize_bound (virtual stored cap : Nat)
    (matchLength : virtual = stored) (storedCap : stored ≤ cap) :
    virtual ≤ cap := by omega

theorem descending_length (parent child : Nat) (hp : 0 < parent)
    (guard : 2*child ≤ parent) : child < parent := by omega

#print axioms padded_width
#print axioms lift_safety
#print axioms reverse_coverage
#print axioms materialize_bound
#print axioms descending_length
end ATGRoot1767
