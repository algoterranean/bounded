import Std
set_option linter.unusedVariables false

namespace A2382
/-- Correct polarity of a decoded deterministic terminal record. -/
def Good {X W : Type} (V : X → W → Prop) (x : X) (challenge own : W) (yes : Bool) : Prop :=
  if yes then V x own else ¬ V x challenge

theorem local_transport {X Y W Z : Type} (V : X → W → Prop) (S : Y → Z → Prop)
    (k : X → Y) (fw : X → W → Z) (bw : X → Z → W)
    (hf : ∀ x w, V x w → S (k x) (fw x w))
    (hb : ∀ x z, S (k x) z → V x (bw x z))
    (x : X) (w : W) (z : Z) (b : Bool) :
    Good S (k x) (fw x w) z b → Good V x w (bw x z) b := by
  cases b with
  | false =>
    simp only [Good, Bool.false_eq_true, if_false]
    intro h hv
    exact h (hf x w hv)
  | true =>
    simp only [Good, if_true]
    exact hb x z

theorem represented_sat_iff {X Y W Z : Type} (V : X → W → Prop) (S : Y → Z → Prop)
    (k : X → Y) (fw : X → W → Z) (bw : X → Z → W)
    (hf : ∀ x w, V x w → S (k x) (fw x w))
    (hb : ∀ x z, S (k x) z → V x (bw x z)) (x : X) :
    (∃ w, V x w) ↔ ∃ z, S (k x) z := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨fw x w,hf x w h⟩
  · rintro ⟨z,h⟩
    exact ⟨bw x z,hb x z h⟩

theorem compose_witness_maps {X Y Z W V U : Type}
    (P : X → W → Prop) (Q : Y → V → Prop) (R : Z → U → Prop)
    (f : X → Y) (g : Y → Z)
    (a : X → W → V) (b : X → V → W)
    (c : Y → V → U) (d : Y → U → V)
    (ha : ∀ x w, P x w → Q (f x) (a x w))
    (hb : ∀ x v, Q (f x) v → P x (b x v))
    (hc : ∀ y v, Q y v → R (g y) (c y v))
    (hd : ∀ y u, R (g y) u → Q y (d y u)) :
    (∀ x w, P x w → R (g (f x)) (c (f x) (a x w))) ∧
    (∀ x u, R (g (f x)) u → P x (b x (d (f x) u))) :=
  ⟨fun x w h => hc _ _ (ha _ _ h), fun x u h => hb _ _ (hd _ _ h)⟩

/-- Existence of one common source code/degree; transformation chosen outside instance quantifiers. -/
theorem common_code_transfer {E U X W Z E' U' Y V T : Type}
    (P : E → U → X → W → Z → Prop) (Q : E' → U' → Y → V → T → Prop)
    (D : Y → Prop) (k : X → Y) (project : X → W → V)
    (code : E' → E) (degree : E' → U' → U) (tr : E' → U' → X → W → T → Z)
    (can : ∀ x, D (k x))
    (transport : ∀ e u x w r, Q e u (k x) (project x w) r →
      P (code e) (degree e u) x w (tr e u x w r))
    (h : ∃ e u, ∀ y v, D y → ∃ r, Q e u y v r) :
    ∃ e u, ∀ x w, ∃ z, P e u x w z := by
  obtain ⟨e,u,h⟩ := h
  refine ⟨code e,degree e u,?_⟩
  intro x w
  obtain ⟨r,hr⟩ := h (k x) (project x w) (can x)
  exact ⟨tr e u x w r,transport e u x w r hr⟩

/-- Nonproof of a stronger implication target transfers only in the stated direction. -/
theorem negative_direction (A B : Prop) (h : B → A) : ¬ A → ¬ B :=
  fun hn hb => hn (h hb)

theorem polynomial_base_exp (a b k d t : Nat) (hb : b ≤ a^k) (ht : t ≤ b^d) :
    t ≤ a^(k*d) := by
  calc
    t ≤ b^d := ht
    _ ≤ (a^k)^d := Nat.pow_le_pow_left hb d
    _ = a^(k*d) := (Nat.pow_mul a k d).symm

#print axioms local_transport
#print axioms represented_sat_iff
#print axioms compose_witness_maps
#print axioms common_code_transfer
#print axioms negative_direction
#print axioms polynomial_base_exp
end A2382
