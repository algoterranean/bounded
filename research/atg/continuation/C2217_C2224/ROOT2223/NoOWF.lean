import Std
namespace ROOT2223
theorem verified_seed_legal {S A R : Type} (g : S→A×R) (Legal : A→R→Prop)
    (h : ∀ s,Legal (g s).1 (g s).2) (a:A) (s:S) (he:(g s).1=a) :
    Legal a (g s).2 := by
  rw [← he]
  exact h s

theorem inverted_prefix_extracts {S A R W : Type} (g:S→A×R)
    (Legal:A→R→Prop) (Val:A→W→Prop) (Extract:A→R→W)
    (legal:∀ s,Legal (g s).1 (g s).2)
    (cover:∀ a r,Legal a r→Val a (Extract a r))
    (a:A)(s:S)(he:(g s).1=a) :
    Val a (Extract a (g s).2) :=
  cover a (g s).2 (verified_seed_legal g Legal legal a s he)

theorem inversion_coverage_disjunction {S A R W : Type} (g:S→A×R)
    (Legal:A→R→Prop) (Val:A→W→Prop) (E:List (A→R→W))
    (legal:∀ s,Legal (g s).1 (g s).2)
    (cover:∀ a r,Legal a r→∃ e∈E,Val a (e a r))
    (a:A)(s:S)(he:(g s).1=a) :
    ∃ e∈E,Val a (e a (g s).2) :=
  cover a (g s).2 (verified_seed_legal g Legal legal a s he)

theorem failure_of_cover_yields_avoidance {S A R W : Type} (g:S→A×R)
    (Val:A→W→Prop) (E:List (A→R→W))
    (s:S)
    (h:¬∃ e∈E,Val (g s).1 (e (g s).1 (g s).2)) :
    ∀ e∈E,¬Val (g s).1 (e (g s).1 (g s).2) := by
  intro e he H
  exact h ⟨e,he,H⟩

def nsum : List Nat→Nat
 | []=>0
 | x::xs=>x+nsum xs
theorem member_le_sum (xs:List Nat)(a:Nat)(h:a∈xs) : a≤nsum xs := by
 induction xs with
 | nil => simp at h
 | cons x xs ih =>
   rcases List.mem_cons.mp h with rfl|h'
   · simp [nsum]
   · have h0:=ih h'; simp only [nsum];omega
-- Integer-count formulation of averaging over possible padded seed lengths.
-- One good length suffices, uniformly chosen among poly-many lengths.
theorem one_good_length (xs:List Nat)(g q:Nat)(hg:g∈xs)(hq:q≤g) : q≤nsum xs :=
 Nat.le_trans hq (member_le_sum xs g hg)

-- If the extractor built by trying every padded length fails on a
-- common anchor marginal with noticeable mass, and one inversion length
-- has smaller failure, some successful legal prefix defeats extraction.
theorem legal_failure_overlap (failure invFailure goodFailure:Nat)
    (h:failure≤invFailure+goodFailure) (hgap:invFailure<failure) :
    0<goodFailure := by omega
#print axioms legal_failure_overlap
#print axioms verified_seed_legal
#print axioms inverted_prefix_extracts
#print axioms inversion_coverage_disjunction
#print axioms failure_of_cover_yields_avoidance
#print axioms member_le_sum
#print axioms one_good_length
end ROOT2223
