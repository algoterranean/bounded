import Std

theorem timeoutLower (t T : Nat) (completeBy : t ≤ T → False) : T < t :=
  Nat.lt_of_not_ge completeBy

theorem prefixPreserved (parent zero one picked : Prop)
    (h : parent → zero ∨ one) (p : parent)
    (choose : picked ↔ zero) :
    (picked → zero) ∧ (¬picked → one) := by
  constructor
  · exact choose.mp
  · intro hn
    rcases h p with hz | ho
    · exact False.elim (hn (choose.mpr hz))
    · exact ho

theorem trialFailureTimeout (failure timeout : Prop)
    (h : ¬timeout → ¬failure) (hf : failure) : ¬¬timeout := by
  intro hn
  exact h hn hf

theorem listFailure (Trial : Nat → Prop) (e : Nat) (L : List Nat)
    (he : e ∈ L) (allFail : ∀ j ∈ L, ¬Trial j) : ¬Trial e :=
  allFail e he

theorem yesPolar (sat dummy actual : Bool) (h : dummy = actual)
    (hyes : dummy = true → sat = true)
    (hno : sat = true → actual = true) : dummy = sat := by
  cases sat <;> cases dummy <;> simp_all

#print axioms timeoutLower
#print axioms prefixPreserved
#print axioms trialFailureTimeout
#print axioms listFailure
#print axioms yesPolar
