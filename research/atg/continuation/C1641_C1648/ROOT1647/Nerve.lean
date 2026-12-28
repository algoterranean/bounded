import Std
namespace ROOT1647
def Sub {V : Type} (E S : V → Prop) := ∀ v, E v → S v
def Face {V : Type} (Forbidden : (V → Prop) → Prop) (S : V → Prop) :=
  ∀ E, Forbidden E → ¬ Sub E S

theorem face_downward {V : Type} (Forbidden : (V → Prop) → Prop)
    (S T : V → Prop) (hS : Face Forbidden S) (inc : Sub T S) :
    Face Forbidden T := by
  intro E hE hsub
  exact hS E hE (fun v hv => inc v (hsub v hv))

theorem forbidden_lift_conflict {V W Z : Type}
    (E S : V → Prop) (Val : V → W → Prop) (J : Z → Prop)
    (present : ∀ v, S v → ∃ w, Val v w)
    (forbidden : Sub E S)
    (lift : (∀ v, E v → ∃ w, Val v w) → ∃ z, J z)
    (protect : ∀ z, ¬ J z) : False := by
  obtain ⟨z,hz⟩ := lift (fun v hv => present v (forbidden v hv))
  exact protect z hz

theorem proper_face_boundary {V : Type} (S : V → Prop)
    (missing : ∃ v, ¬ S v) :
    ¬ Sub (fun _ : V => True) S := by
  rintro full
  obtain ⟨v,hv⟩ := missing
  exact hv (full v trivial)

theorem round_budget (m r used : Nat) (h : r < m) (hUsed : used ≤ r) :
    used < m := by omega

theorem no_full_if_bounded (used : Nat → Nat) (r m : Nat)
    (step : ∀ i, used (i+1) ≤ used i+1) (start : used 0=0)
    (h : r < m) : used r < m := by
  have haux : ∀ i, used i ≤ i := by
    intro i
    induction i with
    | zero => simp [start]
    | succ i ih => have hs := step i; omega
  exact round_budget m r (used r) h (haux r)

#print axioms face_downward
#print axioms forbidden_lift_conflict
#print axioms proper_face_boundary
#print axioms round_budget
#print axioms no_full_if_bounded
end ROOT1647
