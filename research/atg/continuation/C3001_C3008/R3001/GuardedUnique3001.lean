import Std
namespace R3001
variable {A : Type} (V : A→(Nat→Bool)→Prop)

-- A selected side refutation says no actual completion can have that bit.
def SideRefuted (V : A→(Nat→Bool)→Prop) (a : A) (i : Nat) (bad : Bool) :=
    ∀ w,V a w→w i ≠ bad

theorem bit_extract {a : A} {i : Nat} {bad : Bool}
    (h : SideRefuted V a i bad) {w : Nat→Bool} (hw : V a w) :
    w i = !bad := by
  have hn := h w hw
  cases bad <;> cases he : w i <;> simp_all

-- On any visible tuple having an actual witness, all extracted private
-- bits agree with it.  No requirement on hidden-split tuples.
theorem visible_compensation
    (visible : A→Prop) (bad : A→Nat→Bool)
    (proofs : ∀ a,visible a→∀ i,SideRefuted V a i (bad a i))
    {a : A} (ha : visible a) {w : Nat→Bool} (hw : V a w) :
    V a (fun i => !(bad a i)) := by
  have he : w = (fun i => !(bad a i)) := funext (fun i => bit_extract V (proofs a ha i) hw)
  rw [←he]
  exact hw

theorem outside_on_failed_menu {menu : List A} (legal : A→Prop)
    (visible : A→Prop) (proj : (Nat→Bool)→A) (lift : A→(Nat→Bool))
    (hmenu : ∀ a, a∈menu ↔ visible a)
    (projection : ∀ w,V (proj w) w→legal (proj w))
    (comp : ∀ w,V (proj w) w→visible (proj w)→V (proj w) (lift (proj w)))
    (fail : ¬ ∃ a∈menu,V a (lift a)) {w : Nat→Bool} (hw : V (proj w) w) :
    legal (proj w) ∧ proj w ∉ menu := by
  refine ⟨projection w hw,?_⟩
  intro hm
  exact fail ⟨proj w,hm,comp w hw ((hmenu _).mp hm)⟩

#print axioms bit_extract
#print axioms visible_compensation
#print axioms outside_on_failed_menu
end R3001
