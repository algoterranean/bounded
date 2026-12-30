import Std
namespace A2221
theorem conditional_count_bound (total bad badActive k : Nat)
 (subset : badActive ≤ bad) (global : bad*k ≤ total) :
 badActive*k ≤ total := Nat.le_trans (Nat.mul_le_mul_right k subset) global
theorem overlap_good (failure inversionBad joint : Nat)
 (h : failure ≤ inversionBad+joint) (gap : inversionBad < failure) :
 0 < joint := by omega
theorem transferred_failure (baseFailure defect targetFailure : Nat)
 (h : baseFailure ≤ targetFailure+defect) (hd : defect < baseFailure) :
 0 < targetFailure := by omega
theorem active_preimage_safe {S O R : Type} (g : S → O) (decode : S → R)
 (active : O → Prop) (check : O → R → Prop)
 (refinement : ∀ s, active (g s) → check (g s) (decode s))
 (o : O) (s : S) (ha : active o) (he : g s = o) :
 check o (decode s) := by
 rw [← he] at ha ⊢
 exact refinement s ha
theorem loop_verifies_good_seed {I R : Type} (legal : I → R → Prop)
 (indices : List I) (goodI : I) (goodR : R)
 (hi : goodI ∈ indices) (hr : legal goodI goodR) :
 ∃ i, i ∈ indices ∧ ∃ r, legal i r := ⟨goodI,hi,goodR,hr⟩
theorem decoder_anchor_safety {A F W C : Type} (ValA : A → W → Prop)
 (ValF : F → W → Prop) (receipt : A → F → C → Prop)
 (project : A → F → C → W → W)
 (h : ∀ a f c w, receipt a f c → ValF f w → ValA a (project a f c w))
 (a : A) (f : F) (c : C) (hc : receipt a f c)
 (omitted : ∀ w, ¬ ValA a w) : ∀ w, ¬ ValF f w := by
 intro w hw
 exact omitted _ (h a f c w hc hw)
#print axioms conditional_count_bound
#print axioms overlap_good
#print axioms transferred_failure
#print axioms active_preimage_safe
#print axioms loop_verifies_good_seed
#print axioms decoder_anchor_safety
end A2221
