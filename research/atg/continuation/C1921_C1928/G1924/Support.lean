import Std
namespace G1924

theorem support_bound {W R : Type} (ws : List W) (f : W → R) (b : Nat)
    (h : ws.length ≤ b) : (ws.map f).length ≤ b := by simpa using h

theorem projected_range {W R : Type} (ws : List W) (f : W → R)
    (w : W) (hw : w ∈ ws) : f w ∈ ws.map f :=
  List.mem_map.mpr ⟨w, hw, rfl⟩

theorem low_rank_guard (n s m : Nat) (h : s ≤ n / 2) : s + (n + 1) / 2 ≤ m + n + 1 := by omega

theorem exemption_safe {F W : Type} (Ord Ex Accepted : F → Prop) (Val : F → W → Prop)
    (h : ∀ f, Accepted f → Ord f ∨ Ex f)
    (o : ∀ f, Ord f → ∀ w, ¬ Val f w)
    (e : ∀ f, Ex f → ∀ w, ¬ Val f w) : ∀ f, Accepted f → ∀ w, ¬Val f w := by
  intro f hf w
  rcases h f hf with ho | he
  · exact o f ho w
  · exact e f he w

theorem min_forbids_comparator {W C : Type} (Reach : W → Prop) (Less : C → Prop)
    (decode : C → W) (lt : W → W → Prop) (w : W)
    (minimal : ∀ z, Reach z → ¬lt z w)
    (compose : ∀ c, Less c → Reach (decode c) ∧ lt (decode c) w) :
    ∀ c, ¬Less c := by
  intro c hc
  obtain ⟨hr,hl⟩ := compose c hc
  exact minimal _ hr hl

#print axioms support_bound
#print axioms projected_range
#print axioms low_rank_guard
#print axioms exemption_safe
#print axioms min_forbids_comparator
end G1924
