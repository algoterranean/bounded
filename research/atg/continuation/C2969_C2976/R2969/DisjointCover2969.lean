import Std
namespace R2969
variable {Y W : Type}
variable (R : Y→Bool→W→Prop)
def Pos (y : Y) (b : Bool) : Prop := ∃ w,R y b w
def functional : Prop := ∀ y,¬(Pos R y false ∧ Pos R y true)

theorem single_label (hf : functional R) {y : Y} {b c : Bool}
    (h : Pos R y b) (h' : Pos R y c) : b=c := by
  cases b <;> cases c
  · rfl
  · exact False.elim (hf y ⟨h,h'⟩)
  · exact False.elim (hf y ⟨h',h⟩)
  · rfl

-- A completed bounded-degree closure certifies absence only of
-- that label. It is not a SAT oracle or total proof-system decider.
variable (reject : Y→Bool→Bool)
def separator (y : Y) : Bool := if reject y false then true else false

theorem separator_correct
    (sound : ∀ y b,reject y b=true→¬Pos R y b)
    (complete_wrong : ∀ y b,Pos R y b→reject y (!b)=true) :
    ∀ y b,Pos R y b→separator reject y=b := by
  intro y b h
  cases b
  · have hn : reject y false=false := by
      cases he : reject y false
      · rfl
      · exact False.elim (sound y false he h)
    simp [separator,hn]
  · have hr := complete_wrong y true h
    simpa [separator] using hr

theorem wrong_side_escape
    (sound : ∀ y b,reject y b=true→¬Pos R y b)
    (fails : ¬ ∀ y b,Pos R y b→separator reject y=b) :
    ∃ y b,Pos R y b ∧ reject y (!b)=false := by
  classical
  by_cases he : ∃ y b,Pos R y b ∧ reject y (!b)=false
  · exact he
  · apply False.elim
    apply fails
    apply separator_correct R reject sound
    intro y b hp
    cases hr : reject y (!b)
    · exact False.elim (he ⟨y,b,hp,hr⟩)
    · rfl

theorem local_two_prefix_cover
    (sound : ∀ y b,reject y b=true→¬Pos R y b)
    (cover : ∀ y,Pos R y false∨Pos R y true →
      reject y false=true ∨ reject y true=true) :
    ∀ y b,Pos R y b→reject y (!b)=true := by
  intro y b h
  cases b
  · rcases cover y (Or.inl h) with h0|h1
    · exact False.elim (sound y false h0 h)
    · exact h1
  · rcases cover y (Or.inr h) with h0|h1
    · exact h0
    · exact False.elim (sound y true h1 h)

#print axioms single_label
#print axioms separator_correct
#print axioms wrong_side_escape
#print axioms local_two_prefix_cover
end R2969
