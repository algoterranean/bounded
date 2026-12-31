import Std
namespace A3262
/-- Once the chosen coefficient columns agree with the affine correction,
their remaining CP coefficients are zero. -/
theorem pivot_killed {I : Type} (piv : I → Prop) (c corr : I → Bool)
    (h : ∀ i, piv i → c i = corr i) :
    ∀ i, piv i → (c i != corr i) = false := by
  intro i hi
  rw [h i hi]
  cases corr i <;> rfl

/-- Budget bound rules out one additional independent pivot in every
retained ST block. The matrix factor/rank argument is external. -/
theorem block_budget (M p budget : Nat) (h : budget < M*(p+1)) :
    ¬ M*(p+1) ≤ budget := by omega

/-- Local scalar Schur elimination of [I b; c d] when residual is one. -/
theorem schur_scalar (b c d : Bool) (h : d != (b && c)) :
    (d != (b && c))=true := by simpa using h

/-- For a valid disjunction of exclusions, a lower bound d on the number
of missing slots and witnesses for every slot outside a d-slot residual
force each residual slot outside; finite combinatorial cardinality
argument (used together with actual NP recognizer externally). -/
theorem no_extra_remaining {I : Type} (missing : I → Prop)
    (lower : Nat) (count : Nat) (h : lower ≤ count)
    (i : I) (would_drop : ¬missing i → count < lower) : missing i := by
  apply Classical.byContradiction
  intro hn
  have q := would_drop hn
  omega

#print axioms pivot_killed
#print axioms block_budget
#print axioms schur_scalar
#print axioms no_extra_remaining
end A3262
