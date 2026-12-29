import Std
namespace L2158
-- Original constraints split into passive constraints independent of the
-- eliminated output and local ones using that output.
def Satisfies {X Y : Type} (base : X → Prop) (loc : X → Y → Prop)
    (x : X) (y : Y) : Prop := base x ∧ loc x y

theorem project_solution {X Y : Type} (base : X → Prop) (loc : X → Y → Prop)
    (x : X) (y : Y) (h : Satisfies base loc x y) : base x := h.1

theorem lift_total {X Y : Type} (base : X → Prop) (loc : X → Y → Prop)
    (total : ∀ x, ∃ y, loc x y) (x : X) (h : base x) :
    ∃ y, Satisfies base loc x y := by
  obtain ⟨y,hy⟩ := total x
  exact ⟨y,h,hy⟩

-- If subsumption deletes some local clauses, their total extension
-- certificate continues to supply a valid value for the surviving ones.
theorem weakened_total {X Y : Type} (old keep : X → Y → Prop)
    (total : ∀ x, ∃ y, old x y)
    (imp : ∀ x y, old x y → keep x y) :
    ∀ x, ∃ y, keep x y := by
  intro x
  obtain ⟨y,hy⟩ := total x
  exact ⟨y,imp x y hy⟩

-- Reverse lift of two ordered local extension blocks; later block sees
-- an actual reconstructed earlier assignment. No uniqueness is required.
theorem two_lifts {X Y Z : Type} (base : X → Prop)
    (A : X → Y → Prop) (B : X → Y → Z → Prop)
    (ta : ∀ x, ∃ y, A x y) (tb : ∀ x y, ∃ z, B x y z)
    (x : X) (hb : base x) :
    ∃ y z, base x ∧ A x y ∧ B x y z := by
  obtain ⟨y,hy⟩ := ta x
  obtain ⟨z,hz⟩ := tb x y
  exact ⟨y,z,hb,hy,hz⟩

-- Literal Boolean deterministic extension rule: prefer zero when valid.
def chooseValue (valid : Bool → Bool) : Bool := !valid false
theorem chooseValue_ok (valid : Bool → Bool)
    (total : ∃ b, valid b = true) : valid (chooseValue valid) = true := by
  obtain ⟨b,hb⟩ := total
  cases h : valid false
  · cases b <;> simp_all [chooseValue]
  · simp [chooseValue,h]

-- A dropped clause is satisfied if some retained clause subsumes it.
theorem subsumption_sat {L : Type} (sat : L → Prop) (D C : List L)
    (sub : ∀ x ∈ D, x ∈ C) (h : ∃ x ∈ D, sat x) :
    ∃ x ∈ C, sat x := by
  obtain ⟨x,hx,hs⟩ := h
  exact ⟨x,sub x hx,hs⟩

#print axioms project_solution
#print axioms lift_total
#print axioms weakened_total
#print axioms two_lifts
#print axioms chooseValue_ok
#print axioms subsumption_sat
end L2158
