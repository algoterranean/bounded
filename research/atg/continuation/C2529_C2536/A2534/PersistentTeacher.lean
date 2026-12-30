import Lean
namespace ATG.PersistentTeacher2534

inductive Gate where
  | zero
  | not (i : Nat)
  | and (i j : Nat)
  | or (i j : Nat)

def read (vs : List Bool) (i : Nat) : Bool := vs[i]?.getD false

def evalGate (vs : List Bool) : Gate → Bool
  | .zero => false
  | .not i => !read vs i
  | .and i j => read vs i && read vs j
  | .or i j => read vs i || read vs j

def evalGates (vs : List Bool) : List Gate → List Bool
  | [] => vs
  | g::gs => evalGates (vs++[evalGate vs g]) gs

theorem eval_append (vs : List Bool) (a b : List Gate) :
    evalGates vs (a++b) = evalGates (evalGates vs a) b := by
  induction a generalizing vs with
  | nil => rfl
  | cons g gs ih => exact ih (vs++[evalGate vs g])

theorem eval_extends (vs : List Bool) (g : List Gate) :
    ∃ tail, evalGates vs g=vs++tail := by
  induction g generalizing vs with
  | nil => exact ⟨[],by simp [evalGates]⟩
  | cons a g ih =>
    obtain ⟨tail,hh⟩ := ih (vs++[evalGate vs a])
    exact ⟨evalGate vs a :: tail,by simpa [evalGates,List.append_assoc] using hh⟩

theorem read_append_old (vs tail : List Bool) (i : Nat) (h : i<vs.length) :
    read (vs++tail) i=read vs i := by
  simp only [read]
  rw [List.getElem?_append_left h]

/-- Enlarging the persistent DAG does not change a previously
computed output wire. -/
theorem old_output_stable (vs : List Bool) (a b : List Gate) (i : Nat)
    (h : i<(evalGates vs a).length) :
    read (evalGates vs (a++b)) i=read (evalGates vs a) i := by
  obtain ⟨tail,hh⟩ := eval_extends (evalGates vs a) b
  rw [eval_append,hh]
  exact read_append_old _ _ _ h

/-- Literal Boolean residual update: a zero residual leaves a
baseline value unchanged and nonzero residual toggles it. -/
theorem xor_residual (old new : Bool) :
    xor old (xor old new)=new := by
  cases old <;> cases new <;> decide

theorem xor_gate_template (a b : Bool) :
    ((a || b) && !(a && b)) = xor a b := by
  cases a <;> cases b <;> decide

/-- If all actual teacher replies hit their candidates, no proposed
word was outside the range. Adaptive history is already in proposal. -/
theorem all_rounds_refuted {Code Word : Type}
    (eval : Code → Word) (proposal : Nat → Word) (reply : Nat → Code)
    (k : Nat) (hits : ∀ i<k,eval (reply i)=proposal i) :
    ¬ ∃ i<k,∀ c : Code,eval c≠proposal i := by
  rintro ⟨i,hi,h⟩
  exact h (reply i) (hits i hi)

#print axioms eval_append
#print axioms eval_extends
#print axioms read_append_old
#print axioms old_output_stable
#print axioms xor_residual
#print axioms xor_gate_template
#print axioms all_rounds_refuted
end ATG.PersistentTeacher2534
