import Std
namespace D2338

-- The projected set contains only genuinely checked relation witnesses.
theorem projected_subset {X W : Type} (accept : X → W → Prop)
    (L : X → Prop) (sound : ∀ x w, accept x w → L x)
    (x : X) (h : ∃ w, accept x w) : L x := by
  obtain ⟨w,hw⟩ := h
  exact sound x w hw

-- Many-to-one padding: an actual successful index still lies in the exact
-- finite inverse enumeration when its paid bound holds.
theorem inverse_enumeration {m n cap : Nat} (pad : Nat → Nat)
    (h : pad n = m) (hc : n < cap) : n ∈ (List.range cap).filter (fun i => pad i == m) := by
  simp [h,hc]

theorem finite_fiber_bound (m n : Nat) (h : n ≤ 2^m) : n < 2^m+1 := by omega

theorem genuine_success_decoded {F W X : Type} (Val : F → W → Prop)
    (project : W → X) (L : X → Prop) (F : F) (w : W)
    (h : Val F w) (hs : ∀ v, Val F v → L (project v)) : L (project w) := hs w h

theorem capped_retrieval_sound {W : Type} (Val : W → Prop)
    (candidates : List W) (h : ∃ w ∈ candidates, Val w) : ∃ w, Val w := by
  obtain ⟨w,_,hv⟩ := h
  exact ⟨w,hv⟩

theorem clock_product (a b : Nat) : 2^a * 2^b = 2^(a+b) := by simp [Nat.pow_add]

#print axioms projected_subset
#print axioms inverse_enumeration
#print axioms finite_fiber_bound
#print axioms genuine_success_decoded
#print axioms capped_retrieval_sound
#print axioms clock_product
end D2338
