import Std

namespace Z2387
/-- Local proof skeleton matching the prior coordinate/closure lemmas.
    These are independent Std checks, not a rebuilt archived source module. -/
structure Large (I : Type) where
  mem : (I → Prop) → Prop
  whole : mem (fun _ => True)
  mono : ∀ {p q : I → Prop}, (∀ i, p i → q i) → mem p → mem q
  inter : ∀ {p q : I → Prop}, mem p → mem q → mem (fun i => p i ∧ q i)
  not_both : ∀ {p : I → Prop}, mem p → mem (fun i => ¬ p i) → False
  complement : ∀ {p : I → Prop}, ¬ mem p → mem (fun i => ¬ p i)

theorem true_universal_open {I X : Type} (U : Large I) (p : X → Prop)
    (h : ∀ x, p x) (r : I → X) : U.mem (fun i => p (r i)) :=
  U.mono (fun i _ => h (r i)) U.whole

theorem negative_local_check {I X W : Type} (U : Large I) (rep : (I → W) → Prop)
    (V : X → W → Prop) (x : I → X) (w : I → W) (hw : rep w)
    (hn : ¬ ∃ a : I → W, rep a ∧ U.mem (fun i => V (x i) (a i))) :
    U.mem (fun i => ¬ V (x i) (w i)) :=
  U.complement (fun h => hn ⟨w,hw,h⟩)

/-- A single represented terminal trace settles every query challenge after packing.
    'rec' and 'pack' stand for the actual historical chronology/clock and outer codec. -/
theorem pack_challenge {I X W R Z : Type} (U : Large I) (repW : (I → W) → Prop)
    (repR : (I → R) → Prop) (repZ : (I → Z) → Prop)
    (V : X → W → Prop) (H : X → R → Bool → Prop)
    (Q : X → W → Z → Prop) (pack : Bool → R → W → Z)
    (dummy : I → W) (hdummy : repW dummy)
    (pack_rep : ∀ b (r : I → R) (a : I → W), repR r → repW a →
      repZ (fun i => pack b (r i) (a i)))
    (yes_ok : ∀ x r own challenge, H x r true → V x own → Q x challenge (pack true r own))
    (no_ok : ∀ x r own challenge, H x r false → ¬ V x challenge → Q x challenge (pack false r own))
    (x : I → X) (r : I → R) (hr : repR r) (b : Bool)
    (hterminal : U.mem (fun i => H (x i) (r i) b))
    (hcorrect : b = true ↔ ∃ a : I → W, repW a ∧ U.mem (fun i => V (x i) (a i)))
    (w : I → W) (hw : repW w) :
    ∃ z : I → Z, repZ z ∧ U.mem (fun i => Q (x i) (w i) (z i)) := by
  cases b with
  | true =>
    obtain ⟨a,ha,hv⟩ := hcorrect.mp rfl
    refine ⟨fun i => pack true (r i) (a i),pack_rep true r a hr ha,?_⟩
    exact U.mono (fun i h => yes_ok (x i) (r i) (a i) (w i) h.1 h.2) (U.inter hterminal hv)
  | false =>
    have hn : ¬ ∃ a : I → W, repW a ∧ U.mem (fun i => V (x i) (a i)) :=
      fun h => Bool.false_ne_true (hcorrect.mpr h)
    have hinv:=negative_local_check U repW V x w hw hn
    refine ⟨fun i => pack false (r i) (dummy i),pack_rep false r dummy hr hdummy,?_⟩
    exact U.mono (fun i h => no_ok (x i) (r i) (dummy i) (w i) h.1 h.2) (U.inter hterminal hinv)

theorem add_true_axioms_preserves_countermodel {S : Type} (Proof : List S → S → Prop)
    (models : S → Prop) (target negtarget : S)
    (oldax universal : S → Prop)
    (holds_target : models target) (negsem : models negtarget → ¬ models target)
    (oldtrue : ∀ a, oldax a → models a)
    (univtrue : ∀ a, universal a → models a)
    (sound : ∀ Γ p, Proof Γ p → (∀ a ∈ Γ, models a) → models p) :
    ¬ ∃ Γ, (∀ a ∈ Γ, oldax a ∨ universal a) ∧ Proof Γ negtarget := by
  rintro ⟨Γ,hΓ,hp⟩
  apply negsem (sound Γ negtarget hp ?_) holds_target
  intro a ha
  exact (hΓ a ha).elim (oldtrue a) (univtrue a)

/-- Same coordinate interpretation for extensionally equal ordinary function names. -/
theorem fp_alias_independence {I A B : Type} (U : Large I)
    (f g : A → B) (eq : ∀ a, f a = g a) (r : I → A) :
    U.mem (fun i => f (r i) = g (r i)) :=
  true_universal_open U (fun a => f a = g a) eq r

#print axioms true_universal_open
#print axioms negative_local_check
#print axioms pack_challenge
#print axioms add_true_axioms_preserves_countermodel
#print axioms fp_alias_independence
end Z2387
