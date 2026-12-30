import Std
namespace Z1579

theorem soundConditionalGuard (sat pass : Prop) (hs : sat → pass)
    (hw : ¬pass) : ¬sat := by
  intro h
  exact hw (hs h)

theorem terminalInvalidNegative (sat yes valid : Bool)
    (h1 : valid=false)
    (h2 : ¬((yes=true ∧ sat=true) ∨ (yes=false ∧ valid=false))) :
    sat=false ∧ yes=true := by
  cases yes <;> cases sat <;> cases valid <;> simp_all

theorem noSafeFirstFailure (sat yes valid : Bool)
    (safe : yes=false → sat=false)
    (checker : valid=true → sat=true)
    (fail : ¬((yes=true ∧ sat=true) ∨ (yes=false ∧ valid=false))) :
    yes=true ∧ sat=false := by
  cases yes <;> cases sat <;> cases valid <;> simp_all

theorem repairedInvalidPass (valid : Bool) (h : valid=false) :
    (if false then false else !valid)=true := by simp [h]

theorem compactClockFactor (a b c d : Nat) (h1 : a≤c) (h2 : b≤d) :
    a*b≤c*d := Nat.mul_le_mul h1 h2

#print axioms soundConditionalGuard
#print axioms terminalInvalidNegative
#print axioms noSafeFirstFailure
#print axioms repairedInvalidPass
#print axioms compactClockFactor
end Z1579
