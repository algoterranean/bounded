import Std
namespace A2406
theorem boundedAbsolute {A H : Type} (emb : H → A)
    (P : A → Prop) (Q : H → Prop)
    (agree : ∀ h, Q h ↔ P (emb h))
    (least : (∃ a, P a) → ∃ h, P (emb h)) :
    (∃ h, Q h) ↔ ∃ a, P a := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨emb h,(agree h).mp hh⟩
  · intro ha
    obtain ⟨h,hh⟩ := least ha
    exact ⟨h,(agree h).mpr hh⟩
theorem anchorOmitted {A : Type} (T : List A) (V : A → Bool)
    (allBad : ∀ a, a ∈ T → V a = false) :
    ¬∃ a, a ∈ T ∧ V a = true := by
  rintro ⟨a,hm,hv⟩
  rw [allBad a hm] at hv
  contradiction
theorem menuCorrect {A : Type} (actual : A → Prop)
    (V : A → Bool) (value : A → Bool) (answer : Bool)
    (sound : ∀ a, V a = true → actual a)
    (unique : ∀ a, actual a → value a = answer)
    (a : A) (hit : V a = true) : value a = answer :=
  unique a (sound a hit)
theorem witnessInHull {A H : Type} (emb : H → A)
    (R : A → A → Prop) (f : H → H)
    (valid : ∀ h, R (emb h) (emb (f h))) :
    ∀ h, ∃ v, R (emb h) (emb v) :=
  fun h => ⟨f h,valid h⟩
theorem traceClosureBarrier {A H : Type} (emb : H → A) (Trace : A → A)
    (closed : ∀ h, ∃ k, emb k = Trace (emb h)) (x : H) :
    ¬ (∀ k, emb k ≠ Trace (emb x)) := by
  intro none
  obtain ⟨k,hk⟩ := closed x
  exact none k hk
#print axioms boundedAbsolute
#print axioms anchorOmitted
#print axioms menuCorrect
#print axioms witnessInHull
#print axioms traceClosureBarrier
end A2406
