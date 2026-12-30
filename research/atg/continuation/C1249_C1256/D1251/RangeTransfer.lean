import Std

namespace D1251

-- At a single actual genuine failure, a local decoder from source
-- preimages to successful old replies would supply a non-range point.
theorem actual_failure_avoids {Seed Output : Type}
    (C : Seed → Output) (y : Output) (replyOK : Seed → Prop)
    (noReply : ∀ s, ¬ replyOK s)
    (decode : ∀ s, C s = y → replyOK s) :
    ∀ s, C s ≠ y := fun s hs => noReply s (decode s hs)

-- A pointwise certified implication from source range equality to no
-- actual failure, at a concretely evaluated Bad=true.
theorem concrete_bad_proves_nonrange {Seed Output : Type}
    (C : Seed → Output) (y : Output) (bad : Prop)
    (hb : bad) (cert : ∀ s, C s = y → ¬ bad) :
    ∀ s, C s ≠ y := fun s hs => cert s hs hb

-- General finite disjunction transfer: local valid reply implications
-- can use the entire previous history, as long as the old disjunction
-- is defeated if every reply is valid.
theorem finite_reply_transfer {I : Type} (inds : List I)
    (ok hit : I → Bool)
    (oldWins : inds.any (fun i => ! ok i) = true)
    (decode : ∀ i ∈ inds, hit i = true → ok i = true) :
    inds.any (fun i => ! hit i) = true := by
  obtain ⟨i, hi, hbad⟩ := List.any_eq_true.mp oldWins
  apply List.any_eq_true.mpr
  refine ⟨i, hi, ?_⟩
  cases hh : hit i
  · decide
  · have hgood:=decode i hi hh
    simp_all

-- If actual hard pairs are available on every compiler instance, a
-- claimed universal morphism yields a successful range avoider.
theorem universal_local_decoder_avoids
    {Instance Seed Output Pair : Type}
    (C : Instance → Seed → Output)
    (chooseBad : Instance → Pair)
    (bad : Instance → Pair → Prop)
    (candidate : Instance → Pair → Output)
    (hbad : ∀ c, bad c (chooseBad c))
    (decode : ∀ c p s, C c s = candidate c p → ¬ bad c p) :
    ∀ c s, C c s ≠ candidate c (chooseBad c) :=
  fun c s hs => decode c (chooseBad c) s hs (hbad c)

#print axioms actual_failure_avoids
#print axioms concrete_bad_proves_nonrange
#print axioms finite_reply_transfer
#print axioms universal_local_decoder_avoids
end D1251
