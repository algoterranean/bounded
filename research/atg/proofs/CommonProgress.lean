import Std

namespace ATG.CommonProgress

/-- A stage which preserves a term and reveals a genuinely new required edge
strictly increases the number of known edges. No cardinality claim about
an edge universe is needed: the known edge lists use the term's own order. -/
theorem length_grows {Edge : Type} {old new : List Edge}
    (included : old.Sublist new)
    (fresh : ∃ e, e ∈ new ∧ e ∉ old) :
    old.length < new.length := by
  have hle := included.length_le
  apply Nat.lt_of_le_of_ne hle
  intro heq
  have hEq := included.eq_of_length heq
  obtain ⟨e, hm, hn⟩ := fresh
  exact hn (hEq.symm ▸ hm)

/-- Every survivor at stage i has acquired at least i known edges.
The no-resurrection and strict progress conditions are checked only on
terms that are still live (unresolved and consistent) at the new stage. -/
theorem survivor_rank {Term Edge : Type}
    (live : Nat → Term → Prop)
    (known : Nat → Term → List Edge)
    (persistent : ∀ i t, live (i+1) t → live i t)
    (progress : ∀ i t, live (i+1) t →
      (known i t).Sublist (known (i+1) t) ∧
      ∃ e, e ∈ known (i+1) t ∧ e ∉ known i t) :
    ∀ i t, live i t → i ≤ (known i t).length := by
  intro i
  induction i with
  | zero => intro t ht; omega
  | succ i ih =>
    intro t ht
    have hlo := ih t (persistent i t ht)
    obtain ⟨hsub, hfresh⟩ := progress i t ht
    have hgrow := length_grows hsub hfresh
    omega

/-- If each live term is still missing a required edge of a term of size ≤ r,
no term survives r stages. The proper-sublist condition expresses
that a surviving consistent term has not already become determined. -/
theorem no_survivors {Term Edge : Type}
    (r : Nat)
    (live : Nat → Term → Prop)
    (known : Nat → Term → List Edge)
    (required : Term → List Edge)
    (bound : ∀ t, (required t).length ≤ r)
    (liveProper : ∀ i t, live i t →
      (known i t).Sublist (required t) ∧ known i t ≠ required t)
    (persistent : ∀ i t, live (i+1) t → live i t)
    (progress : ∀ i t, live (i+1) t →
      (known i t).Sublist (known (i+1) t) ∧
      ∃ e, e ∈ known (i+1) t ∧ e ∉ known i t) :
    ∀ t, ¬ live r t := by
  intro t ht
  have hrank := survivor_rank live known persistent progress r t ht
  obtain ⟨hsub, hne⟩ := liveProper r t ht
  have hle := hsub.length_le
  have hbound := bound t
  have heq : (known r t).length = (required t).length := by omega
  exact hne (hsub.eq_of_length heq)

/-- A cumulative query cost with a per-stage budget has the usual
multiplicative budget even when a stage uses fewer queries. -/
theorem cumulative_budget (queries : Nat → Nat) (b : Nat)
    (initial : queries 0 = 0)
    (step : ∀ i, queries (i+1) ≤ queries i + b) :
    ∀ i, queries i ≤ i*b := by
  intro i
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [Nat.succ_mul]
    have hs := step i
    omega

/-- Abstract verified common switching-tree stage invariant.
The result is term resolution together with the E316 budget 4*r*r*s.
This does not establish the hypotheses about restriction strategies. -/
theorem switching_stage_bound {Term Edge : Type}
    (r s : Nat)
    (live : Nat → Term → Prop)
    (known : Nat → Term → List Edge)
    (required : Term → List Edge)
    (bound : ∀ t, (required t).length ≤ r)
    (liveProper : ∀ i t, live i t →
      (known i t).Sublist (required t) ∧ known i t ≠ required t)
    (persistent : ∀ i t, live (i+1) t → live i t)
    (progress : ∀ i t, live (i+1) t →
      (known i t).Sublist (known (i+1) t) ∧
      ∃ e, e ∈ known (i+1) t ∧ e ∉ known i t)
    (queries : Nat → Nat)
    (initial : queries 0 = 0)
    (step : ∀ i, queries (i+1) ≤ queries i + 4*r*s) :
    (∀ t, ¬ live r t) ∧ queries r ≤ 4*r*r*s := by
  constructor
  · exact no_survivors r live known required bound liveProper persistent progress
  · have h := cumulative_budget queries (4*r*s) initial step r
    calc
      queries r ≤ r * (4*r*s) := h
      _ = 4*r*r*s := by ac_rfl

end ATG.CommonProgress
#print axioms ATG.CommonProgress.switching_stage_bound
