import Std
namespace R2105

theorem fourBranchUnsat {V A : Type} (valid : V → Prop)
    (J : Bool → Bool → A → Prop)
    (actualA actualB : Bool)
    (win : ¬∃ q,J actualA actualB q)
    (trans : ∀ v, valid v → ∀ a b, ∃ q,J a b q) :
    ¬∃ v,valid v := by
  intro ⟨v,hv⟩
  exact win (trans v hv actualA actualB)

theorem bothLaterForcesMismatch (a actualA actualB : Bool)
    {R : Bool → Bool → Prop} (h0 : R a false) (h1 : R a true)
    (win : ¬R actualA actualB) : actualA ≠ a := by
  intro h
  cases actualB
  · exact win (h ▸ h0)
  · exact win (h ▸ h1)

theorem maskBound (mass agreements accept err : Nat)
    (h : mass+accept≤2*agreements) (hard : 2*agreements≤mass+2*err) :
    accept≤2*err := by omega

theorem coherentLift {Y V : Type} (feas : Y → Prop) (valid : V → Prop)
    (obs1 obs2 : V → Y → Prop)
    (lift : ∀ y,feas y → ∃ v,valid v ∧ obs1 v y ∧ obs2 v y)
    (y : Y) (hy : feas y) :
    ∃ v, valid v ∧ obs1 v y ∧ obs2 v y := lift y hy

theorem localClause {Y L : Type} (region final : Y → Prop)
    (lit : L → Y → Prop)
    (check : ∀ y l,region y → ¬final y → lit l y → False) :
    ∀ y,region y → (∃ l,lit l y) → final y := by
  classical
  intro y hr ⟨l,hl⟩
  by_cases hf : final y
  · exact hf
  · exact False.elim (check y l hr hf hl)

theorem falseClauseInvalid {L : Type} (clause : L → Prop)
    (valid : Prop) (requires : valid → ∃ l,clause l)
    (allFalse : ∀ l,¬clause l) : ¬valid := by
  intro hv
  obtain ⟨l,hl⟩ := requires hv
  exact allFalse l hl

theorem sameReply {P R : Type} (reply : P → R) (p q : P) (h : p=q) :
    reply p=reply q := congrArg reply h

#print axioms fourBranchUnsat
#print axioms bothLaterForcesMismatch
#print axioms maskBound
#print axioms coherentLift
#print axioms localClause
#print axioms falseClauseInvalid
#print axioms sameReply
end R2105
