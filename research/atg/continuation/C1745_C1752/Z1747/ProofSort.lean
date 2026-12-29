import Std
namespace Z1747

/-- Universal proof-sort provenance + actual length carrier transfers safety. -/
theorem decoded_safety {F H S P W B J : Type}
    (Valid : F → H → S → Prop) (Auth : P → F → H → Prop)
    (Val : F → W → Prop) (Target : J → Prop)
    (decode : F → H → S → P) (carrier : P → B)
    (psize : P → Nat) (blen : B → Nat)
    (applyProof : P → F → H → W → B → J)
    (prov : ∀ f h s, Valid f h s → Auth (decode f h s) f h)
    (sizeEq : ∀ p, blen (carrier p) = psize p)
    (sound : ∀ p f h w b, Auth p f h → Val f w →
       psize p ≤ blen b → Target (applyProof p f h w b))
    (hidden : ¬∃ j, Target j) (f : F) (h : H) (s : S)
    (hv : Valid f h s) : ¬∃ w, Val f w := by
  intro hw
  obtain ⟨w,hw⟩ := hw
  apply hidden
  refine ⟨applyProof (decode f h s) f h w (carrier (decode f h s)), ?_⟩
  exact sound _ _ _ _ _ (prov f h s hv) hw (by rw [sizeEq]; exact Nat.le_refl _)

/-- Guarded nested Apply needs a strict bound on the actual child, not only its handle. -/
theorem apply_guard_descent (child budget declared parent : Nat)
    (hc : child ≤ budget) (hb : budget ≤ declared) (hd : declared < parent) :
    child < parent := Nat.lt_of_le_of_lt (Nat.le_trans hc hb) hd

theorem no_budget_from_rank_only (rank : Nat) (L : Nat → Nat)
    (h : ∀ b, L b < rank) : ¬∃ b, rank ≤ L b := by
  intro hb
  obtain ⟨b,hb⟩ := hb
  exact (Nat.not_le_of_gt (h b)) hb

/-- A polynomial exponent family is unbounded over a fixed paid exponent. -/
theorem padded_family_unbounded (n k : Nat) (hn : n ≥ 2) :
    ∃ j, n^k < n^j := by
  refine ⟨k+1,?_⟩
  rw [Nat.pow_succ]
  have hp : 0 < n^k := Nat.pow_pos (by omega)
  have hh : n^k < n^k * 2 := by omega
  exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ hn)

#print axioms decoded_safety
#print axioms apply_guard_descent
#print axioms no_budget_from_rank_only
#print axioms padded_family_unbounded
end Z1747
