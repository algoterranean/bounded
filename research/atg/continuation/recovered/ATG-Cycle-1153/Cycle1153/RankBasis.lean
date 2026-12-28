import Std

namespace C1153

-- Abstract GF(2) span. The theorem only needs zero and addition closure.
inductive Span {V : Type} (zero : V) (add : V → V → V)
    (B : V → Prop) : V → Prop where
  | base {x} : B x → Span zero add B x
  | zero : Span zero add B zero
  | add {x y} : Span zero add B x → Span zero add B y → Span zero add B (add x y)

theorem span_mono {V : Type} {z : V} {a : V → V → V}
    {B C : V → Prop} (h : ∀ x, B x → Span z a C x)
    {x : V} (hx : Span z a B x) : Span z a C x := by
  induction hx with
  | base hb => exact h _ hb
  | zero => exact Span.zero
  | add _ _ ihx ihy => exact Span.add ihx ihy

theorem span_annihilator {V : Type} {z : V} {a : V → V → V}
    {B : V → Prop} (ok : V → Prop) (hz : ok z)
    (ha : ∀ x y, ok x → ok y → ok (a x y))
    (hb : ∀ x, B x → ok x) {x} (hx : Span z a B x) : ok x := by
  induction hx with
  | base h => exact hb _ h
  | zero => exact hz
  | add _ _ ihx ihy => exact ha _ _ ihx ihy

theorem span_linear_image {V W : Type} {z : V} {a : V → V → V}
    {zw : W} {aw : W → W → W} {B : V → Prop} {C : W → Prop}
    (f : V → W) (hz : f z = zw) (ha : ∀ x y, f (a x y) = aw (f x) (f y))
    (hb : ∀ x, B x → Span zw aw C (f x)) {x} (hx : Span z a B x) :
    Span zw aw C (f x) := by
  induction hx with
  | base h => exact hb _ h
  | zero => rw [hz]; exact Span.zero
  | add _ _ ihx ihy => rw [ha]; exact Span.add ihx ihy

def ReachNext {V W : Type} (R : V → Prop) (f : Bool → V → W) (y : W) : Prop :=
  ∃ b x, R x ∧ y = f b x

theorem next_span {V W : Type} {z : V} {a : V → V → V}
    {zw : W} {aw : W → W → W} {R B : V → Prop}
    (f : Bool → V → W) (hz : ∀ b, f b z = zw)
    (ha : ∀ b x y, f b (a x y) = aw (f b x) (f b y))
    (h : ∀ x, R x → Span z a B x) {y}
    (hy : ReachNext R f y) : Span zw aw (ReachNext B f) y := by
  obtain ⟨b, x, hx, rfl⟩ := hy
  apply span_linear_image (f b) (hz b) (ha b) _ (h x hx)
  intro v hv
  exact Span.base ⟨b, v, hv, rfl⟩

theorem next_actual {V W : Type} {R B : V → Prop}
    (f : Bool → V → W) (h : ∀ x, B x → R x) {y}
    (hy : ReachNext B f y) : ReachNext R f y := by
  obtain ⟨b,x,hx,rfl⟩ := hy
  exact ⟨b,x,h x hx,rfl⟩

-- Rank menu argument: largest available menu entry dominates the exact rank.
theorem rank_menu_exact {r v : Nat} (menu : Nat → Prop)
    (hr : menu r) (hv : v ≤ r) (hmax : ∀ u, menu u → u ≤ r → u ≤ v) :
    v = r := by
  exact Nat.le_antisymm hv (hmax r hr (Nat.le_refl _))

-- A full independent rank certificate annihilating the basis suffices.
theorem full_basis_correct {V : Type} {z : V} {a : V → V → V}
    {Rows B : V → Prop} (ok : V → Prop)
    (hz : ok z) (ha : ∀ x y, ok x → ok y → ok (a x y))
    (hb : ∀ x, B x → ok x)
    (full : ∀ x, Rows x → Span z a B x) :
    ∀ x, Rows x → ok x := by
  intro x hx
  exact span_annihilator ok hz ha hb (full x hx)

theorem xor_annihilator (x y : Bool) (hx : x = false) (hy : y = false) :
    (x ^^ y) = false := by simp [hx,hy]

theorem three_clause_bad (a b c : Bool) :
    ((!a && !b && !c) = false) ↔ (a || b || c) = true := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms span_mono
#print axioms span_annihilator
#print axioms span_linear_image
#print axioms next_span
#print axioms next_actual
#print axioms rank_menu_exact
#print axioms full_basis_correct
#print axioms xor_annihilator
#print axioms three_clause_bad

end C1153
