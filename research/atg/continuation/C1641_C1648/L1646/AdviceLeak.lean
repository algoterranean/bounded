import Std

namespace L1646

theorem short_success_cover {F T A : Type}
    (cover : F → A → Prop) (chosen : T → A → Prop)
    (short : T → Prop) (tx : F → T)
    (hit : ∀ f, ∃ a, chosen (tx f) a ∧ cover f a)
    (f : F) (h : short (tx f)) :
    ∃ t a, short t ∧ chosen t a ∧ cover f a := by
  obtain ⟨a, ha, hc⟩ := hit f
  exact ⟨tx f,a,h,ha,hc⟩

theorem tail_bound_counts (success shortHit longHit cap : Nat)
    (split : success ≤ shortHit + longHit) (shortBound : shortHit ≤ cap) :
    success ≤ cap + longHit := by omega

theorem forced_long_count (success shortHit longHit cap : Nat)
    (split : success ≤ shortHit + longHit) (shortBound : shortHit ≤ cap) :
    success - cap ≤ longHit := by omega

theorem fold_checked_tier {A F B P : Type} (Neg : F → Prop)
    (Adm : A → Prop) (Check : A → F → B → P → Prop)
    (sound : ∀ a f b p, Adm a → Check a f b p → Neg f)
    (a : A) (f : F) (ha : Adm a)
    (hit : ∃ bp : B × P, Check a f bp.1 bp.2) : Neg f := by
  obtain ⟨⟨b,p⟩, hp⟩ := hit
  exact sound a f b p ha hp

#print axioms short_success_cover
#print axioms tail_bound_counts
#print axioms forced_long_count
#print axioms fold_checked_tier
end L1646
