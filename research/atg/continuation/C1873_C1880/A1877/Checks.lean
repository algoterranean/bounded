import Std
namespace A1877

def project (s : List Nat) (y : Nat → Bool) := s.map y

theorem projectionFactor {s t : List Nat} {x y : Nat → Bool}
    (sub : ∀ i, i ∈ t → i ∈ s) (agree : ∀ i, i ∈ s → x i = y i) :
    ∀ i, i ∈ t → x i = y i := by
  intro i hi; exact agree i (sub i hi)

theorem nonlinearFactor (f : Bool → Bool → Bool) {a b c d : Bool}
    (h₁ : a = c) (h₂ : b = d) : f a b = f c d := by rw [h₁,h₂]

theorem exactAdaptiveKey {α β : Type} (arg : α → β → Nat) {x x' : α} {r r' : β}
    (h₁ : x = x') (h₂ : r = r') : arg x r = arg x' r' := by rw [h₁,h₂]

theorem projectedRows (s : List Nat) (cap : Nat) (h : ∀ x, x ∈ s → x ≤ cap) :
    s.sum ≤ s.length * cap := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem beforeParent (before : Nat → Prop) (birth parent : Nat)
    (h : ∀ i, before i → i < parent) (hb : before birth) : birth < parent := h _ hb
#print axioms projectedRows
end A1877
