import LiteralLaws
import PindClosure
namespace D2602
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
noncomputable section

/-- Combined actual literal source-bound PIND reduction. If a model
satisfies these explicit true universal-open radix formulas, the given
source-local producer premise, and this specific strict Σ₁ᵇ PIND
instance, it has the guarded table at every counter. No claim that bare
S₂ proves the source-local producer or all the radix formulas. -/
theorem source_chain_literal_completion (M:Structure)(A:LiteralRadixLaws M)
    (raw s t:M.Carrier)(H:LocalSource M raw s t)
    (hp:Holds M ![s,raw,t] guardPind):
    ∀ x:M.Carrier,Holds M ![x,s,raw,t] guardTable:=
  source_chain_from_pind M (literal_to_semantic M A) raw s t H hp

#print axioms source_chain_literal_completion
end
end D2602
