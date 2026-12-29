import Std
namespace A2229
theorem projected_response {Seed Z R P : Type} (go : Seed → Z × R × P)
 (V : Z → R → P → Prop) (valid : ∀ s, V (go s).1 (go s).2.1 (go s).2.2)
 (s : Seed) (z : Z) (r : R) (hz : (go s).1 = z) (hr : (go s).2.1 = r) :
 V z r (go s).2.2 := by
 rw [← hz, ← hr]
 exact valid s
theorem padding_good_loop {T S : Type} (ts : List T) (Good : T → S → Prop)
 (t : T) (s : S) (ht : t ∈ ts) (hs : Good t s) :
 ∃ u, u ∈ ts ∧ ∃ v, Good u v := ⟨t,ht,s,hs⟩
theorem transfer_failure (actualFail tvBound freshFail a b : Nat)
 (ha : actualFail ≤ a) (hb : tvBound ≤ b)
 (h : freshFail ≤ actualFail+tvBound) :
 freshFail ≤ a+b := by omega
theorem success_after_transfer (total actualFail tvBound freshFail : Nat)
 (h : freshFail ≤ actualFail+tvBound)
 (small : actualFail+tvBound < total) : 0 < total-freshFail := by omega
theorem witness_list_failure {S : Type} (legal hit : S → Prop)
 (h : ¬ ∀ s, legal s → hit s)
 (dec : ∀ s, Decidable (hit s)) : ¬ ¬ ∃ s, legal s ∧ ¬ hit s := by
 intro hn
 apply h
 intro s hs
 letI := dec s
 by_cases ht : hit s
 · exact ht
 · exact False.elim (hn ⟨s,hs,ht⟩)
#print axioms projected_response
#print axioms padding_good_loop
#print axioms transfer_failure
#print axioms success_after_transfer
#print axioms witness_list_failure
end A2229
