import Std
namespace Z2027

/-- A genuinely dangerous raw challenge descends to a reachable leaf.
    If that leaf is stored with a genuine witness, the native solver
    must already have returned YES. -/
theorem fresh_leaf {K W : Type} (Reach Stored : K → Prop)
    (Val : K → W → Prop) (yes : Prop)
    (covered : ∀ k, Reach k → Stored k → yes)
    (k : K) (hR : Reach k) (hV : ∃ w, Val k w) (hn : ¬ yes) :
    ¬ Stored k ∧ ∃ w, Val k w := by
  exact ⟨fun hs => hn (covered k hR hs),hV⟩

theorem moment_covered {K : Type} (Reach Easy : K → Prop) (yes : Prop)
    (baseline : ∀ k, Reach k → Easy k → yes)
    (k : K) (hr : Reach k) (hn : ¬ yes) : ¬ Easy k :=
  fun he => hn (baseline k hr he)

theorem section_yields_yes {A B : Type} (F : A → Prop) (G : B → Prop)
    (lift : B → A) (sound : ∀ b, G b → F (lift b))
    (w : B) (hw : G w) : ∃ a, F a := ⟨lift w,sound w hw⟩

theorem already_stored_no_failure {W : Type} (Val : W → Prop)
    (yes : Prop) (stored : ∃ w, Val w)
    (cover : (∃ w, Val w) → yes) : yes := cover stored

theorem chart_mismatch :
    ∃ (NativeReach RepairReach Stored : Bool → Prop),
      (∃ k, RepairReach k ∧ Stored k) ∧
      (∃ k, NativeReach k) ∧
      (∀ k, NativeReach k → ¬ Stored k) := by
  refine ⟨fun k => k=false, fun k => k=true, fun k => k=true, ?_, ?_, ?_⟩
  · exact ⟨true,rfl,rfl⟩
  · exact ⟨false,rfl⟩
  · intro k hn hs
    rw [hn] at hs
    contradiction

theorem hard_projection {W H : Type} (Valid : W → Prop) (Hard : H → Prop)
    (p : W → H) (sound : ∀ w, Valid w → Hard (p w))
    (w : W) (h : Valid w) : ∃ y, Hard y := ⟨p w,sound w h⟩

theorem finite_stage_common (S T : Nat → Prop)
    (sub : ∀ n, T n → S n)
    (old : ∀ n, S n → n>0)
    (fresh : ∀ n, T n → n≠1)
    (n : Nat) (h : T n) : n>0 ∧ n≠1 :=
  ⟨old n (sub n h),fresh n h⟩

#print axioms fresh_leaf
#print axioms moment_covered
#print axioms section_yields_yes
#print axioms already_stored_no_failure
#print axioms chart_mismatch
#print axioms hard_projection
#print axioms finite_stage_common
end Z2027
