import Std
namespace C1159
-- Abstract witness-transport with checking in both directions.
theorem selector_forward {X W P : Type} (native : X → W → Prop)
    (res : X → P → Prop) (build : X → W → P)
    (hb : ∀ x w, native x w → res x (build x w))
    (f : X → W) (hf : ∀ x, native x (f x)) :
    ∀ x, res x (build x (f x)) := by
  intro x
  exact hb x (f x) (hf x)

theorem selector_backward {X W P : Type} (native : X → W → Prop)
    (res : X → P → Prop) (extract : X → P → W)
    (he : ∀ x p, res x p → native x (extract x p))
    (g : X → P) (hg : ∀ x, res x (g x)) :
    ∀ x, native x (extract x (g x)) := by
  intro x
  exact he x (g x) (hg x)

theorem witness_exists_iff {X W P : Type} (native : X → W → Prop)
    (res : X → P → Prop) (build : X → W → P) (extract : X → P → W)
    (hb : ∀ x w, native x w → res x (build x w))
    (he : ∀ x p, res x p → native x (extract x p)) (x : X) :
    (∃ w, native x w) ↔ ∃ p, res x p := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨build x w,hb x w hw⟩
  · rintro ⟨p,hp⟩
    exact ⟨extract x p,he x p hp⟩

def switch (y a b : Bool) : Bool := (!y || a) && (y || b)

theorem switch_false_anchor {y a b : Bool} (hb : b = false)
    (h : switch y a b = true) : y = true ∧ a = true := by
  cases y <;> cases a <;> cases b <;> simp [switch] at *

theorem switch_extend (a : Bool) (h : a = true) (b : Bool) :
    switch true a b = true := by simp [switch,h]

theorem nonempty_horizon {W : Type} (R : W → Prop) (len : W → Nat)
    (m n : Nat) (hmn : m ≤ n)
    (h : ∃ w, R w ∧ len w ≤ m) : ∃ w, R w ∧ len w ≤ n := by
  obtain ⟨w,hw,hl⟩ := h
  exact ⟨w,hw,Nat.le_trans hl hmn⟩

#print axioms selector_forward
#print axioms selector_backward
#print axioms witness_exists_iff
#print axioms switch_false_anchor
#print axioms switch_extend
#print axioms nonempty_horizon
end C1159
