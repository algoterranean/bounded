import Std
namespace ATG.C3067

-- Guarded CNF's semantic satisfiability: branch-local private variables
-- may be assigned independently; selector is a genuine single bit.
def Mixed (F : α → Prop) (G : β → Prop) (s : Bool) (x : α) (y : β) : Prop :=
  (s = true → F x) ∧ (s = false → G y)

theorem mixed_true (F : α → Prop) (G : β → Prop) (x : α) (y : β) :
    Mixed F G true x y ↔ F x := by simp [Mixed]

theorem mixed_false (F : α → Prop) (G : β → Prop) (x : α) (y : β) :
    Mixed F G false x y ↔ G y := by simp [Mixed]

theorem mixed_unsat (F : α → Prop) (G : β → Prop)
    (hf : ∀ x, ¬F x) (hg : ∀ y, ¬G y) :
    ∀ s x y, ¬Mixed F G s x y := by
  intro s x y h
  cases s with
  | false => exact hg y ((mixed_false F G x y).mp h)
  | true => exact hf x ((mixed_true F G x y).mp h)

-- Model endpoint: branch restriction of each pure certificate is valid,
-- hence any pure certificate of the combined formula contradicts the
-- negative endpoint for the appropriate original branch.
theorem mixed_only {P Q M : γ → Prop} (f g h : γ)
    (hp : P f) (hq : Q g) (hnp : ¬P g) (hnq : ¬Q f)
    (rp : P h → P g) (rq : Q h → Q f)
    (join : P f → Q g → M h) :
    P f ∧ ¬Q f ∧ Q g ∧ ¬P g ∧ M h ∧ ¬(P h ∨ Q h) := by
  refine ⟨hp,hnq,hq,hnp,join hp hq,?_⟩
  intro e
  exact e.elim (fun h => hnp (rp h)) (fun h => hnq (rq h))

#print axioms mixed_true
#print axioms mixed_false
#print axioms mixed_unsat
#print axioms mixed_only
end ATG.C3067
