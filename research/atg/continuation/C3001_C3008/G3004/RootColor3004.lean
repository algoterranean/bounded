import Std

namespace RootColor3004

def Proper (G : Nat → Nat → Prop) (c : Nat → Nat) : Prop :=
  ∀ v w, G v w → c v ≠ c w

def Bits (c : Nat → Nat) : Prop := ∀ v, c v = 0 ∨ c v = 1

theorem visible_coloring {G : Nat → Nat → Prop} {x : Nat → Nat}
    {a b : Nat} (h : a ≠ b) (hx : ∀ v, x v = a ∨ x v = b)
    (hp : Proper G x) :
    ∃ c, Bits c ∧ Proper G c := by
  let c := fun v => if x v = a then 0 else 1
  refine ⟨c, ?_, ?_⟩
  · intro v
    by_cases hv : x v = a <;> simp [c,hv]
  · intro v w he hc
    have hn := hp v w he
    rcases hx v with hv|hv <;> rcases hx w with hw|hw
    · exact hn (hv.trans hw.symm)
    · simp [c,hv,hw,Ne.symm h] at hc
    · simp [c,hv,hw,Ne.symm h] at hc
    · exact hn (hv.trans hw.symm)

theorem bit_coloring_lift {G : Nat → Nat → Prop} {c : Nat → Nat}
    {a b : Nat} (h : a ≠ b) (hc : Bits c) (hp : Proper G c) :
    ∃ x, (∀ v, x v = a ∨ x v = b) ∧ Proper G x := by
  let x := fun v => if c v = 0 then a else b
  refine ⟨x, ?_, ?_⟩
  · intro v
    by_cases hv : c v = 0 <;> simp [x,hv]
  · intro v w he hx
    have hn := hp v w he
    rcases hc v with hv|hv <;> rcases hc w with hw|hw
    · exact hn (hv.trans hw.symm)
    · simp [x,hv,hw,h] at hx
    · simp [x,hv,hw,Ne.symm h] at hx
    · exact hn (hv.trans hw.symm)

theorem missed_color {G : Nat → Nat → Prop} {x : Nat → Nat}
    {a b : Nat} (h : a ≠ b) (hp : Proper G x)
    (hn : ¬ ∃ c, Bits c ∧ Proper G c) :
    ∃ v, x v ≠ a ∧ x v ≠ b := by
  classical
  by_cases hneg : ∃ v, x v ≠ a ∧ x v ≠ b
  · exact hneg
  · exfalso
    apply hn
    apply visible_coloring h _ hp
    intro v
    by_cases ha : x v = a
    · exact Or.inl ha
    · by_cases hb : x v = b
      · exact Or.inr hb
      · exact False.elim (hneg ⟨v,ha,hb⟩)

-- The CRT sign map; mixed sign is the exact complement of the diagonal.
theorem mixed_sign {p q : Bool} (h : ¬ (p = q)) :
    (p = false ∧ q = true) ∨ (p = true ∧ q = false) := by
  cases p <;> cases q <;> simp_all

#print axioms visible_coloring
#print axioms bit_coloring_lift
#print axioms missed_color
#print axioms mixed_sign
end RootColor3004
