import Std
namespace Root2287

-- Dictionary model as a finite list of distinct paid positive keys.
theorem promote_strict {K : Type} (ks : List K) (k : K) (h : k ∉ ks) :
    (k :: ks).length = ks.length + 1 ∧ (k :: ks).Nodup = ks.Nodup := by
  constructor
  · rfl
  · apply propext
    simp [List.nodup_cons, h]

theorem preserve_old {K : Type} (ks : List K) (k a : K) (h : a ∈ ks) :
    a ∈ k :: ks := List.mem_cons_of_mem _ h

theorem progress_bound (p old new : Nat) (h : new = old+1) (hb : new ≤ p) :
    old < p := by omega

theorem no_further_hit {K W : Type} (Kof : K → K) (Val : K → W → Prop)
    (ks : List K) (F : K) (w : W)
    (closed : ∀ x v, Val x v → Kof x ∈ ks) (hno : Kof F ∉ ks) :
    ¬ Val F w := fun hw => hno (closed F w hw)

theorem transport_positive {F K W V : Type} (Kof : F → K) (VF : F → W → Prop)
    (VK : K → V → Prop) (tr : F → W → V)
    (h : ∀ f w, VF f w → VK (Kof f) (tr f w))
    (f : F) (w : W) (hw : VF f w) : ∃ v, VK (Kof f) v :=
  ⟨tr f w, h f w hw⟩

theorem lift_accepted {F K W V : Type} (Kof : F → K) (VF : F → W → Prop)
    (VK : K → V → Prop) (lift : F → V → W)
    (h : ∀ f v, VK (Kof f) v → VF f (lift f v))
    (f : F) (v : V) (hv : VK (Kof f) v) : ∃ w, VF f w :=
  ⟨lift f v, h f v hv⟩

theorem suffix_tautology (core : Prop) (taut : Prop) (ht : taut) :
    (core ∧ taut) ↔ core := ⟨fun h => h.1, fun h => ⟨h,ht⟩⟩

theorem final_advice_correct {F K : Type} (Kof : F → K) (sat : F → Prop)
    (good : K → Prop) (ks : List K) (h₁ : ∀ f, sat f ↔ good (Kof f))
    (h₂ : ∀ k, good k ↔ k ∈ ks) (f : F) :
    sat f ↔ Kof f ∈ ks := (h₁ f).trans (h₂ (Kof f))

#print axioms promote_strict
#print axioms preserve_old
#print axioms progress_bound
#print axioms no_further_hit
#print axioms transport_positive
#print axioms lift_accepted
#print axioms suffix_tautology
#print axioms final_advice_correct
end Root2287
