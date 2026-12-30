import Std
namespace RangeHull2631
def InRange {M : Type} (valid : M → Prop) (G : M → M) (y : M) : Prop :=
  ∃ c, valid c ∧ G c = y

theorem surjective_iff_ambient {M : Type} (H cap valid : M → Prop) (G : M → M)
    (choose : M → M) (closed : ∀ y, H y → H (choose y))
    (correct : ∀ y, InRange valid G y → valid (choose y) ∧ G (choose y) = y) :
    (∀ y, H y → cap y → ∃ c, H c ∧ valid c ∧ G c = y) ↔
    ∀ y, H y → cap y → InRange valid G y := by
  constructor
  · intro h y hy hc
    obtain ⟨c,_,hv,he⟩ := h y hy hc
    exact ⟨c,hv,he⟩
  · intro h y hy hc
    exact ⟨choose y,closed y hy,(correct y (h y hy hc)).1,(correct y (h y hy hc)).2⟩

theorem avoid_closed_contradiction {M : Type} (H cap valid : M → Prop) (G : M → M)
    (a : M) (avoid : M → M) (ha : H a)
    (closed : ∀ x, H x → H (avoid x))
    (hcap : cap (avoid a)) (miss : ¬ InRange valid G (avoid a))
    (surj : ∀ y, H y → cap y → ∃ c,H c ∧ valid c ∧ G c = y) : False := by
  obtain ⟨c,_,hv,he⟩ := surj (avoid a) (closed a ha) hcap
  exact miss ⟨c,hv,he⟩

theorem selector_no_miss {M : Type} (cap valid : M → Prop) (G : M → M)
    (menu : List M) (selected : M)
    (select : (∃ y ∈ menu, cap y ∧ ¬ InRange valid G y) →
      cap selected ∧ ¬ InRange valid G selected)
    (h : cap selected → InRange valid G selected) :
    ∀ y ∈ menu, cap y → InRange valid G y := by
  intro y hy hc
  apply Classical.byContradiction
  intro hm
  obtain ⟨hs,hn⟩ := select ⟨y,hy,hc,hm⟩
  exact hn (h hs)

-- One two-gate identity: NAND(x,x), then NAND(neg,neg).
def nand (a b : Bool) : Bool := !(a && b)
theorem two_buffer (x : Bool) : nand (nand x x) (nand x x) = x := by cases x <;> rfl
-- A three-gate identity creates constant1 using x and its negation.
theorem three_buffer (x : Bool) : nand (nand x x) (nand x (nand x x)) = x := by
  cases x <;> rfl

theorem zero_from_three (x : Bool) :
    nand (nand x (nand x x)) (nand x (nand x x)) = false := by
  cases x <;> rfl

theorem exact_padding (d : Nat) (hd : 2 ≤ d) : ∃ a b : Nat, d = 2*a+3*b := by
  by_cases h : d % 2 = 0
  · exact ⟨d/2,0,by omega⟩
  · exact ⟨(d-3)/2,1,by omega⟩

theorem high_zero (x l : Nat) (hx : x < 2^l) : x / 2^l = 0 :=
  Nat.div_eq_of_lt hx

#print axioms surjective_iff_ambient
#print axioms avoid_closed_contradiction
#print axioms selector_no_miss
#print axioms two_buffer
#print axioms three_buffer
#print axioms zero_from_three
#print axioms exact_padding
#print axioms high_zero
end RangeHull2631
