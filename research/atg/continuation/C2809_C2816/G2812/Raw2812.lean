import PaperII
namespace ATG.PaperII.Raw2812
def bclause (a : List (Nat×Bool)) : List Literal :=
  a.map fun (i,b)=>⟨i,!b⟩
/-- Concrete raw no-good clause for one local assignment. -/
theorem exact_forbidden (w:Word)(a:List (Nat×Bool))
    (h:∀ t∈a,w[t.1]?=some t.2):
    (bclause a).any (litTrue w)=false := by
  induction a with
  | nil=>rfl
  | cons t a ih=>
    have ht:=h t (by simp)
    have hrest : ∀ t∈a,w[t.1]?=some t.2 := fun t ht=>h t (by simp [ht])
    cases t with
    | mk i b =>
      change (litTrue w ⟨i,!b⟩ || (bclause a).any (litTrue w)) = false
      rw [ih hrest]
      cases b <;> simp [litTrue,ht]

theorem two_place (x y:Bool):
    ¬((x.toNat+y.toNat)%2=0 ∧ (x.toNat+y.toNat)%3=1):=by
  cases x <;> cases y <;> decide

#print axioms exact_forbidden
#print axioms two_place
end ATG.PaperII.Raw2812
