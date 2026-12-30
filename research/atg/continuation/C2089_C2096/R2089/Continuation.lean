import Std
namespace R2089

theorem continuationUnsat {A B : Type} (Q1 : Prop) (Q2 : A → Prop)
    (Q3 : A → B → Prop) (first : Q1)
    (win : ∀ a b, ¬ (Q1 ∧ Q2 a ∧ Q3 a b)) :
    ¬ ∃ a b, Q2 a ∧ Q3 a b := by
  intro ⟨a,b,h2,h3⟩
  exact win a b ⟨first,h2,h3⟩

theorem earlyTransfer {V A B : Type} (Val : V → Prop)
    (Q2 : A → Prop) (Q3 : A → B → Prop)
    (mk : V → A) (last : V → B)
    (h2 : ∀ v, Val v → Q2 (mk v))
    (h3 : ∀ v, Val v → Q3 (mk v) (last v))
    (unsat : ¬∃ a b,Q2 a ∧ Q3 a b) : ¬∃ v,Val v := by
  intro ⟨v,hv⟩
  exact unsat ⟨mk v,last v,h2 v hv,h3 v hv⟩

theorem lateSpecialize {V A B : Type} (Val : V → Prop)
    (Q2 : A → Prop) (Q3 : A → B → Prop)
    (a : A) (mk : V → B) (h2 : Q2 a)
    (h3 : ∀ v,Val v → Q3 a (mk v))
    (unsat : ¬∃ x y,Q2 x ∧ Q3 x y) : ¬∃ v,Val v := by
  intro ⟨v,hv⟩
  exact unsat ⟨a,mk v,h2,h3 v hv⟩

theorem localFirstHit (valid : Bool) :
    (if valid then valid=true else valid=false) := by cases valid <;> simp

theorem fixedYesTransfer {V : Type} (Val : V → Prop) (Core : Prop)
    (hc : Core) (v : V) (hv : Val v) : Core ∧ Val v := ⟨hc,hv⟩

theorem repeatedPair {P R : Type} (pair₁ pair₂ : P) (reply : P → R)
    (h : pair₁=pair₂) : reply pair₁=reply pair₂ := congrArg reply h

theorem encodingUnsat {A B : Type} (P : A → Prop) (CNF : B → Prop)
    (extract : B → A) (sound : ∀ b,CNF b → P (extract b))
    (unsat : ¬∃ a,P a) : ¬∃ b,CNF b := by
  intro ⟨b,hb⟩
  exact unsat ⟨extract b,sound b hb⟩

theorem noLiteralSelfMatch (rawLen histBits cnfLen : Nat)
    (scan : rawLen≤histBits) (encoded : histBits<cnfLen)
    (same : rawLen=cnfLen) : False := by omega

#print axioms noLiteralSelfMatch
#print axioms continuationUnsat
#print axioms earlyTransfer
#print axioms lateSpecialize
#print axioms localFirstHit
#print axioms fixedYesTransfer
#print axioms repeatedPair
#print axioms encodingUnsat
end R2089
