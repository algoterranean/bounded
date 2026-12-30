import Std
set_option autoImplicit false
namespace CausalRank1244

theorem dual_projection_hit {Guess Par Seed Witness : Type}
    (A : Guess → Par) (lift : Seed → Guess) (b : Par)
    (Dec : Guess → Witness) (Val : Witness → Prop)
    (onto : ∀ y, ∃ t, A (lift t) = y)
    (validCoset : ∀ x, A x = b → Val (Dec x)) :
    ∃ t, Val (Dec (lift t)) := by
  rcases onto b with ⟨t,ht⟩
  exact ⟨t,validCoset (lift t) ht⟩

theorem earlier_no_excludes {Seed Witness : Type}
    (tested : Seed → Prop) (Dec : Seed → Witness) (Val : Witness → Prop)
    (noValid : ∀ s, tested s → ¬Val (Dec s))
    (hit : ∃ s, tested s ∧ Val (Dec s)) : False := by
  rcases hit with ⟨s,hs,hv⟩
  exact noValid s hs hv

theorem positive_after_fooling (scale uniform gen : Nat)
    (hMajority : 2*uniform > scale)
    (hDist : 4*uniform ≤ 4*gen+scale) : gen > 0 := by omega

theorem disjunctive_candidate_hit {Branch Seeds Witness : Type}
    (slice : Branch → Seeds) (expected : Branch → Seeds)
    (Dec : Branch → Seeds → Witness) (Val : Witness → Prop)
    (hSlices : ∀ j, slice j = expected j)
    (hAny : ∃ j, Val (Dec j (expected j))) :
    ∃ j, Val (Dec j (slice j)) := by
  rcases hAny with ⟨j,hj⟩
  exact ⟨j,by rw [hSlices]; exact hj⟩

theorem causal_coset_contradiction {Guess Par Seed Witness : Type}
    (A : Guess → Par) (lift : Seed → Guess) (b : Par)
    (Dec : Guess → Witness) (Val : Witness → Prop)
    (onto : ∀ y, ∃ t, A (lift t) = y)
    (validCoset : ∀ x, A x = b → Val (Dec x))
    (earlierNo : ∀ t, ¬Val (Dec (lift t))) : False := by
  rcases dual_projection_hit A lift b Dec Val onto validCoset with ⟨t,ht⟩
  exact earlierNo t ht

#print axioms dual_projection_hit
#print axioms earlier_no_excludes
#print axioms positive_after_fooling
#print axioms disjunctive_candidate_hit
#print axioms causal_coset_contradiction
end CausalRank1244
