import Std

namespace Root2279

-- The observed row table is functional on a state and its actual scan.
def Consistent {S A B : Type} (R : S → A → B → Prop) :=
  ∀ s a b c, R s a b → R s a c → b = c

theorem relabel_deterministic {S A B T U : Type}
    (R : S → A → B → Prop) (h : Consistent R)
    (f : S → T) (g : B → U) (inj : ∀ a b, f a = f b → a = b)
    (s t : S) (a : A) (b c : B)
    (he : f s = f t) (hb : R s a b) (hc : R t a c) : g b = g c := by
  have hs := inj s t he
  subst t
  exact congrArg g (h s a b c hb hc)

def replay {S A : Type} (step : S → A → S) : S → List A → S
  | s, [] => s
  | s, a :: as => replay step (step s a) as

theorem replay_commutes {S T A : Type} (step : S → A → S)
    (step' : T → A → T) (f : S → T)
    (h : ∀ s a, f (step s a) = step' (f s) a)
    (s : S) (xs : List A) :
    f (replay step s xs) = replay step' (f s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [replay]
    rw [ih, h]

theorem terminal_preservation {S T A : Type} (step : S → A → S)
    (step' : T → A → T) (f : S → T) (label : S → Bool)
    (label' : T → Bool) (h : ∀ s a, f (step s a) = step' (f s) a)
    (hl : ∀ s, label s = label' (f s))
    (s : S) (xs : List A) :
    label (replay step s xs) = label' (replay step' (f s) xs) := by
  rw [hl, replay_commutes step step' f h]

theorem no_negative_on_true {W : Type} (Val : W → Prop) (w : W)
    (valid : Val w) (yes : Bool) (h : yes = false → ¬ Val w) : yes = true := by
  cases yes with
  | false => exact False.elim (h rfl valid)
  | true => rfl

theorem no_positive_on_false {W : Type} (Val : W → Prop)
    (invalid : ∀ w, ¬ Val w) (yes : Bool)
    (h : yes = true → ∃ w, Val w) : yes = false := by
  cases yes with
  | false => rfl
  | true =>
    obtain ⟨w, hw⟩ := h rfl
    exact False.elim (invalid w hw)

theorem packed_trace_state_bound (q b t n : Nat) :
    q+2 ≤ (q+2)*b+(t+1)*(q+2+n+2+15*(t+1))+1 := by
  have h : q+2 ≤ q+2+n+2+15*(t+1) := by omega
  have h2 : q+2+n+2+15*(t+1) ≤ (t+1)*(q+2+n+2+15*(t+1)) := by
    simp [Nat.add_mul]
  omega

theorem relabeled_terminal_distinct {S T : Type} (f : S → T)
    (inj : ∀ a b, f a = f b → a = b) (a b : S) (h : a ≠ b) :
    f a ≠ f b := fun he => h (inj a b he)

#print axioms relabel_deterministic
#print axioms replay_commutes
#print axioms terminal_preservation
#print axioms no_negative_on_true
#print axioms no_positive_on_false
#print axioms packed_trace_state_bound
#print axioms relabeled_terminal_distinct
end Root2279
