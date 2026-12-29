import Std
namespace L1826

theorem normalizeWitness (Val : α → Prop) (Obs : α → β)
    (normalize : α → α) (target : β)
    (valid : ∀ w, Val w → Val (normalize w))
    (gauged : ∀ w, Val w → Obs (normalize w) = target)
    (w : α) (hw : Val w) : ∃ w', Val w' ∧ Obs w'=target :=
  ⟨normalize w,valid w hw,gauged w hw⟩

theorem decoderCongruence (observe : α → β) (decode : β → γ) (w u : α)
    (h : observe w = observe u) : decode (observe w) = decode (observe u) := congrArg decode h

theorem profileTreeStep (prefixes B labels : Nat) (h : labels ≤ prefixes*(B+2)) : labels ≤ prefixes*(B+2) := h

theorem stableQuotient (obs norm : α → β) (label : β → γ)
    (actual : ∀ x, obs x = norm x) (a b : α) (h : norm a = norm b) : label (obs a) = label (obs b) := by
  rw [actual a, actual b, h]

theorem xorGauge (x v : Bool) : (x ^^ v) ^^ v = x := by cases x <;> cases v <;> decide

#print axioms normalizeWitness
#print axioms decoderCongruence
#print axioms profileTreeStep
#print axioms stableQuotient
#print axioms xorGauge
end L1826
