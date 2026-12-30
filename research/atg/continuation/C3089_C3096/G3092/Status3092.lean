import PaperIITypedNativeTotal
import PaperII
namespace G3092
open ATG.PaperII ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge

/-- The literal typed signed clause occurring in A3006. The physical
    typed verdict is exactly the old native first-terminal history. -/
def SignedClause (E F c a Z W : Str) (d t : Nat) (b : Bool) : Prop :=
  typedVerdict E d F t Z W b ∧ (if b then markedVerify F a else ¬ markedVerify F c)

theorem signed_yes_independent (E F c c' a Z W : Str) (d t : Nat) :
    SignedClause E F c a Z W d t true ↔ SignedClause E F c' a Z W d t true := by
  rfl

theorem signed_no_invalid (E F c c' a Z W : Str) (d t : Nat)
    (h : SignedClause E F c a Z W d t false)
    (bad : ¬markedVerify F c') :
    SignedClause E F c' a Z W d t false := by
  exact ⟨h.1,bad⟩

#print axioms signed_yes_independent
#print axioms signed_no_invalid
end G3092
