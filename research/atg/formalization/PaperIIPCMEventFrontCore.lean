import PaperIIPCMDescriptor
import PaperIIPCMClockIndexed
import PaperIIPCMLiteralLearner
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMEventFrontCore
open PaperI.Native PCMKernelClosure PCMRecordFields PCMEnum ConePack
open PCMRecordCompose PCMDescriptor

/-- Exact syntactic certificate validity. This is intentionally weaker
than clock/trace validity; the literal numeric first-accept decoder does
not impose a bounded clock on its supplied clock list. -/
def certSyntax (w:Word):Bool:=arity 4 w && (decode (nth 3 w)).isSome

theorem certSyntax_rep : BRep certSyntax :=
  PCMConjunctionFull.conjunction _ _ (arity_rep 4)
    (PCMBooleanComp.boolComp _ _ PCMListSemantics.listOK_rep (nth_rep 3))

def conflictSyntax (w:Word):Bool:=
    arity 8 w && certSyntax (nth 5 w) && certSyntax (nth 6 w) && certSyntax (nth 7 w)

theorem conflictSyntax_rep : BRep conflictSyntax :=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (arity_rep 8)
        (PCMBooleanComp.boolComp _ _ certSyntax_rep (nth_rep 5)))
      (PCMBooleanComp.boolComp _ _ certSyntax_rep (nth_rep 6)))
    (PCMBooleanComp.boolComp _ _ certSyntax_rep (nth_rep 7))

/-- A two-field event must have a syntactically decoded numeric
certificate, even when that certificate later fails firstAccept.
The learner emits no conflict from a malformed second field. -/
def eventSyntax (w:Word):Bool:=
    conflictSyntax (nth 0 w) &&
      (arity 1 w || (arity 2 w && certSyntax (nth 1 w)))

theorem eventSyntax_rep : BRep eventSyntax :=
  PCMConjunctionFull.conjunction _ _ (PCMBooleanComp.boolComp _ _ conflictSyntax_rep (nth_rep 0))
    (PCMBooleanClosure.disjunction _ _ (arity_rep 1)
      (PCMConjunctionFull.conjunction _ _ (arity_rep 2)
        (PCMBooleanComp.boolComp _ _ certSyntax_rep (nth_rep 1))))

#print axioms certSyntax_rep
#print axioms conflictSyntax_rep
#print axioms eventSyntax_rep
end ATG.PaperII.PCMEventFrontCore
