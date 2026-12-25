import Std
/- Abstract consequences only. No verification of a SAT compiler,
   unbounded proof search or independence is part of these checks. -/
namespace ATGSelection

theorem exhaustive (goal defect : Prop) (A : Nat → Prop)
    (root : Nat) (translate : A root → goal ∨ defect)
    (step : ∀ j, (∀ i, i < j → A i) → A j ∨ goal ∨ defect) :
    goal ∨ defect := by
  suffices h : ∀ j, A j ∨ goal ∨ defect from (h root).elim translate id
  intro j
  by_cases done : goal ∨ defect
  · exact Or.inr done
  · induction j using Nat.strongRecOn with
    | ind j ih =>
      apply step
      intro i hij
      exact (ih i hij).resolve_right done

theorem incumbent {V : Type} (a : V → Prop) (r : V → Nat)
    (goal defect : Prop) (v : V) (failed : ¬a v)
    (skip : ∀ w, r w < r v → ¬a w → goal)
    (localStep : (∀ w, r w < r v → a w) → a v ∨ goal ∨ defect) :
    goal ∨ defect := by
  by_cases g : goal
  · exact Or.inl g
  · apply Or.resolve_left _ failed
    apply localStep
    intro w hw
    exact Classical.byContradiction fun bad => g (skip w hw bad)

theorem joint {V I : Type} (a : V → Prop) (r : V → Nat)
    (goal : Prop) (v : V) (failed : ¬a v)
    (skip : ∀ w, r w < r v → ¬a w → goal)
    (bad : I → Prop)
    (localStep : ∀ i, (∀ w, r w < r v → a w) → a v ∨ goal ∨ bad i) :
    goal ∨ ∀ i, bad i := by
  by_cases g : goal
  · exact Or.inl g
  · right
    intro i
    exact (incumbent a r goal (bad i) v failed skip (localStep i)).resolve_left g

theorem occupancy (x y cap : Nat) (h : x+y ≤ cap) :
    2*(if 2*x > cap then y else x) ≤ cap := by
  split <;> omega

theorem delayed (b d dp v vp : Nat) (h : b+d ≤ v) (h' : vp ≤ v)
    (h'' : dp ≤ d) :
    b+d+(vp-b-dp-(d-dp))+(v-max vp (b+d)) = v := by omega

theorem fresh (j k : Nat) (h : j < k) : j+1 ≤ k := by omega

#print axioms exhaustive
#print axioms incumbent
#print axioms joint
#print axioms occupancy
#print axioms delayed
#print axioms fresh
end ATGSelection
