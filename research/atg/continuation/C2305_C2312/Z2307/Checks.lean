import Init
namespace ATG.Z2307
def descCost (a b : Nat) := 2*(a+b)+4
theorem constant_pair_cost : descCost 0 1 + descCost 0 1 = 12 := by decide
theorem descriptor_cheaper_long (a b n : Nat) (h : a+b+1 < n) :
    descCost a b < 2*n+2 := by unfold descCost; omega
theorem fixed_stream_escape (n q : Nat) (h : n < q) :
    n+1 ≤ q := by omega
theorem width_lift_sound {R : Type} {D : Type} {W : Type}
    (Val : R → W → Prop) (expand : R → D → W)
    (rel : R → D → Prop)
    (sound : ∀ f d, rel f d → Val f (expand f d))
    (f : R) (d : D) (h : rel f d) : Val f (expand f d) := sound f d h
theorem activated_catalogue {R D : Type}
    (active : R → Prop) (rel : R → D → Prop) (advised : D → Prop)
    (onPath : R → Prop) (challenge : R → Prop) (yes : R → Prop)
    (included : ∀ f, onPath f → challenge f → active f)
    (cover : ∀ f, active f → ∃ d, advised d ∧ rel f d)
    (compiled : ∀ f d, advised d → rel f d → yes f)
    (f : R) (hf : onPath f) (hc : challenge f) : yes f := by
  obtain ⟨d,hd,hr⟩ := cover f (included f hf hc)
  exact compiled f d hd hr
theorem pay_transfer (M old new : Nat) (h1 : new ≤ old) (h2 : old ≤ M) :
    new ≤ M := Nat.le_trans h1 h2
#print axioms constant_pair_cost
#print axioms descriptor_cheaper_long
#print axioms fixed_stream_escape
#print axioms width_lift_sound
#print axioms activated_catalogue
#print axioms pay_transfer
end ATG.Z2307
