import Std
namespace Root2295

theorem recover_anchor {F W A V : Type} (H : F → Prop) (Val : F → W → Prop)
    (VA : A → V → Prop) (a : A) (project : F → W → V)
    (good : ∀ f w, H f → Val f w → VA a (project f w))
    (f : F) (w : W) (hh : H f) (hw : Val f w) : ∃ v, VA a v :=
  ⟨project f w, good f w hh hw⟩

theorem hard_omission {F W A V : Type} (H : F → Prop) (Val : F → W → Prop)
    (VA : A → V → Prop) (a : A) (project : F → W → V)
    (good : ∀ f w, H f → Val f w → VA a (project f w))
    (missing : ∀ v, ¬ VA a v) (f : F) (hh : H f) : ∀ w, ¬ Val f w :=
  fun w hw => missing _ (good f w hh hw)

theorem checked_easy {F W : Type} (Val : F → W → Prop)
    (Easy : F → Prop) (pick : F → W) (h : ∀ f, Easy f → Val f (pick f))
    (f : F) (he : Easy f) : ∃ w, Val f w := ⟨pick f,h f he⟩

theorem residual_progress {K : Type} (keys : List K) (x : K) (h : x ∉ keys) :
    (x :: keys).length = keys.length + 1 ∧ ((x :: keys).Nodup ↔ keys.Nodup) := by
  constructor
  · rfl
  · simp [List.nodup_cons,h]

theorem strict_budget (p old new : Nat) (h : new = old+1) (hb : new ≤ p) :
    old < p := by omega

theorem prefix_conj {T : Type} (P : T → Prop) (xs ys : List T)
    (h : ∀ x, x ∈ xs ++ ys → P x) : ∀ x, x ∈ xs → P x :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem classification {F : Type} (H Easy Hit : F → Prop) (f : F)
    (h : ¬H f) (ans : ¬ (¬H f ∧ (Easy f ∨ Hit f))) :
    ¬Easy f ∧ ¬Hit f :=
  ⟨fun e => ans ⟨h,Or.inl e⟩, fun r => ans ⟨h,Or.inr r⟩⟩

theorem no_recovery_forces_complete {V D : Type} (VA : V → Prop)
    (Done : D → Prop) (result : Sum V D)
    (hr : match result with | .inl v => VA v | .inr d => Done d)
    (none : ∀ v, ¬ VA v) : ∃ d, result = .inr d ∧ Done d := by
  cases result with
  | inl v => exact False.elim (none v hr)
  | inr d => exact ⟨d,rfl,hr⟩

#print axioms recover_anchor
#print axioms hard_omission
#print axioms checked_easy
#print axioms residual_progress
#print axioms strict_budget
#print axioms prefix_conj
#print axioms classification
#print axioms no_recovery_forces_complete
end Root2295
