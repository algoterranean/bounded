import Std
namespace ATG.FixedPoint3297

/-- Any represented maximum of polynomially bounded positive history length
is saturated if an actual appended step would add one. -/
theorem max_history_saturated {H W : Type}
    (Valid : H → Prop) (len : H → Nat)
    (enabled : H → W → Prop) (h : H)
    (maximal : ∀ h', Valid h' → len h' ≤ len h)
    (append : ∀ w, enabled h w → ∃ h', Valid h' ∧ len h' = len h+1) :
    ∀ w, ¬ enabled h w := by
  intro w hw
  obtain ⟨h',hv,hl⟩ := append w hw
  have hh := maximal h' hv
  omega

theorem frontier_max {W : Type} (ok : W → Prop) (score : W → Nat)
    (k : Nat)
    (yes : ∃ w, ok w ∧ k ≤ score w)
    (no : ¬ ∃ w, ok w ∧ k+1 ≤ score w) :
    ∃ w, ok w ∧ score w = k ∧ ∀ z, ok z → score z ≤ score w := by
  obtain ⟨w,hw,hle⟩ := yes
  have up : ∀ z, ok z → score z ≤ k := by
    intro z hz
    by_cases hh : score z ≤ k
    · exact hh
    · exact False.elim (no ⟨z,hz,by omega⟩)
  have h := up w hw
  refine ⟨w,hw,by omega,?_⟩
  intro z hz
  have h' := up z hz
  omega

/-- A first addition outside a closed candidate set is impossible using the
actual upward witness map. The finite first-failure scan is external FP. -/
theorem first_escape_impossible {S I W : Type}
    (sub : S → S → Prop) (mem : I → S → Prop)
    (R : I → S → W → Prop) (s t : S) (i : I) (w : W)
    (hs : sub s t) (hi : ¬ mem i t) (rw : R i s w)
    (transport : sub s t → ∀ a, R i s a → ∃ b, R i t b)
    (closed : ∀ j b, R j t b → mem j t) : False := by
  obtain ⟨w',hw⟩ := transport hs w rw
  exact hi (closed i w' hw)

theorem closed_max_accept {S Y H : Type}
    (state : H → S) (valid : H → Prop)
    (sub : S → S → Prop) (B : Y → S → Prop)
    (h : H) (vh : valid h) (dom : ∀ v, valid v → sub (state v) (state h))
    (mono : ∀ y s t, sub s t → B y s → B y t) :
    ∀ y, (∃ v, valid v ∧ B y (state v)) ↔ B y (state h) := by
  intro y
  constructor
  · rintro ⟨v,hv,hb⟩
    exact mono _ _ _ (dom v hv) hb
  · exact fun hb => ⟨h,vh,hb⟩

#print axioms max_history_saturated
#print axioms frontier_max
#print axioms first_escape_impossible
#print axioms closed_max_accept
end ATG.FixedPoint3297
