import Std
namespace L2062

def localPass {A : Type} (V : A → Bool) (a : Option A) (w : A) : Prop :=
  match a with
  | some x => V x = true
  | none => V w = false

theorem firstKnownPass {A : Type} (V : A → Bool) (a : Option A) (w : A)
    (h1 : ∀ x, a = some x → V x = true)
    (h0 : a = none → V w = false) : localPass V a w := by
  cases ha : a with
  | none => simpa [localPass,ha] using h0 ha
  | some x => simpa [localPass,ha] using h1 x ha

theorem repeatFailure {A : Type} (V : A → Bool) (a : Option A) (w : A)
    (h : ∀ x, a = some x → V x = true)
    (hf : ¬ localPass V a w) : a = none ∧ V w = true := by
  cases ha : a with
  | none => simp_all [localPass]
  | some x => simp_all [localPass]

theorem otherCorrectPass {A : Type} (V : A → Bool) (a : Option A) (w : A)
    (h : ∀ x, a = some x → V x = true)
    (hn : a = none → ∀ y, V y = false) : localPass V a w := by
  exact firstKnownPass V a w h (fun e => hn e w)

theorem onlyFirstFailure {F A : Type} (first current : F) (V : F → A → Bool)
    (a : Option A) (w : A) (h : current ≠ first → localPass (V current) a w)
    (hf : ¬ localPass (V current) a w) : current = first := by
  classical
  by_cases hc : current = first
  · exact hc
  ·
    exact False.elim (hf (h hc))

theorem survival (p a m q η : Nat) (ha : a ≤ p)
    (hm : a ≤ 2*m + η) (hq : q = p-a+m) : p ≤ 2*q+η := by omega

theorem twoStage (N p q e₂ e₃ : Nat)
    (h₂ : N ≤ 2*p+e₂) (h₃ : p ≤ 2*q+e₃)
    (hb : e₂ + 2*e₃ < N) : 0<q := by omega

#print axioms firstKnownPass
#print axioms repeatFailure
#print axioms otherCorrectPass
#print axioms onlyFirstFailure
#print axioms survival
#print axioms twoStage
end L2062
