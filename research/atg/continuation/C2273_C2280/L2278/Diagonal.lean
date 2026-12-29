import Std
namespace L2278

inductive Tag where | malformed | timeout | falseNo | falseYes deriving DecidableEq

-- Abstract genuine native bad certificate conditions. A terminal
-- cannot also be live at its inclusive clock, and sign is deterministic.
structure Run where
  legal : Bool
  timely : Bool
  yes : Bool
  sat : Bool

def Bad (r : Run) : Tag → Prop
  | .malformed => r.legal=false
  | .timeout => r.timely=false
  | .falseNo => r.timely=true ∧ r.yes=false ∧ r.sat=true
  | .falseYes => r.timely=true ∧ r.yes=true ∧ r.sat=false

def flipReply (t : Tag) : Bool := t == .falseNo
def repaired (t : Tag) (s : Bool) : Run := ⟨true,true,flipReply t,s⟩

-- One-shot self-targeted program responds opposite to nominated wrong
-- sign; legal prompt termination defeats all timeout candidates.
theorem nominated_failure_rejected (t : Tag) (s : Bool) :
    ¬ Bad (repaired t s) t := by
  cases t <;> cases s <;> simp [Bad,repaired,flipReply]

theorem actual_sign_sound (r : Run) (h : r.yes=true)
    (hbad : Bad r .falseNo) : False := by
  exact Bool.noConfusion (h.symm.trans hbad.2.1)

theorem actual_no_sound (r : Run) (h : r.yes=false)
    (hbad : Bad r .falseYes) : False := by
  exact Bool.noConfusion (h.symm.trans hbad.2.1)

theorem timeout_rejected (r : Run) (ht : r.timely=true) : ¬Bad r .timeout := by
  intro h
  exact Bool.noConfusion (ht.symm.trans h)

-- A universally valid finder must return a passing Bad certificate
-- even for its self-specialized candidate; diagonal contradicts this.
theorem no_uniform_finder {Code Output : Type}
    (bad : Code→Output→Prop) (find : Code→Output)
    (diagonal : ∃ e,¬bad e (find e)) : ¬∀ e,bad e (find e) := by
  intro h
  obtain ⟨e,he⟩:=diagonal
  exact he (h e)

theorem no_absolute_bad_yes {F W P : Type} (Val : F→W→Prop)
    (Cert : F→P→Prop) (sound : ∀ f p w,Cert f p→Val f w→False)
    (f : F) (p : P) (w : W) (hp : Cert f p) (hw : Val f w) : False :=
  sound f p w hp hw

theorem standard_totality_or_solver {Code Output : Type}
    (bad : Code→Output→Prop) :
    ¬(∀ e,∃ o,bad e o) ↔ ∃ e,∀ o,¬bad e o := by
  classical
  constructor
  · intro h
    by_cases h' : ∃ e,∀ o,¬bad e o
    · exact h'
    · exact False.elim (h (fun e => by
        by_cases he : ∃ o,bad e o
        · exact he
        · exact False.elim (h' ⟨e,fun o ho => he ⟨o,ho⟩⟩)))
  · rintro ⟨e,h⟩ all
    obtain ⟨o,ho⟩:=all e
    exact h o ho

#print axioms nominated_failure_rejected
#print axioms actual_sign_sound
#print axioms actual_no_sound
#print axioms timeout_rejected
#print axioms no_uniform_finder
#print axioms no_absolute_bad_yes
#print axioms standard_totality_or_solver
end L2278
