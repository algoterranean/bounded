import Std
namespace Root2327

theorem paidSlack (L a x b h : Nat)
    (hfit : a*x + b + a*(h+1) ≤ L) :
    a*x + a*(h+1) + b ≤ L := by omega

theorem budgetDecompose (L spent cost : Nat)
    (hs : spent ≤ L) (hc : cost ≤ L-spent) : spent+cost ≤ L := by omega

theorem increasingStage (a R x : Nat) (h : 4*a ≤ R) :
    4*a*x ≤ R*x := Nat.mul_le_mul_right x h

theorem literalSearchExcludes {P V : Type} (run : P → V) (good : V → Prop)
    (paid : P → Prop) (nohit : ∀ p, paid p → ¬good (run p)) :
    ¬∃ p, paid p ∧ good (run p) := by
  intro ex
  obtain ⟨p,hp,hg⟩ := ex
  exact nohit p hp hg

theorem firstOwnerNoCannotContainGood {V : Type} (good : V → Prop)
    (menu : List V) (late : V) (hmiss : ∀ v ∈ menu, ¬good v)
    (hgood : good late) : late ∉ menu :=
  fun h => hmiss late h hgood

theorem lowBranchExcludesRepeat {V : Type} (good : V → Prop)
    (truth : Bool) (complete : (∃ v, good v) → truth = true)
    (no : truth = false) (v : V) (hv : good v) : False := by
  have h := complete ⟨v,hv⟩
  rw [no] at h
  contradiction

theorem capProduct (u v b : Nat) (h : u+v ≤ b) :
    2^u * 2^v ≤ 2^b := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem costRelative (steps allowance scale : Nat)
    (h : steps ≤ allowance) : steps*scale ≤ allowance*scale :=
  Nat.mul_le_mul_right scale h

#print axioms paidSlack
#print axioms budgetDecompose
#print axioms increasingStage
#print axioms literalSearchExcludes
#print axioms firstOwnerNoCannotContainGood
#print axioms lowBranchExcludesRepeat
#print axioms capProduct
#print axioms costRelative
end Root2327
