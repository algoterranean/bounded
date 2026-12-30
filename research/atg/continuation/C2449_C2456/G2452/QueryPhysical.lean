import Serializer
import TupleWords
namespace G2452
open ATG.PaperII ATG.PaperII.LocalTableau2445 ATG.C2438 G2436 G2444
open ATG.BinaryPVFormation
noncomputable section

/-- Exact raw historical physical formula bits, with one unique terminal
marker (not a double marker). -/
theorem SelectorFamily.query_bits (S : SelectorFamily n k) (x : Args n) :
 (evalTerm S.queryTerm x).bits=encodeCNF (tableauCNF (S.P x) (evalTerm S.tClock x).size) := by
 rw [S.queryTerm_exact,←mark_eq,markedWord_bits]
 rfl

#print axioms SelectorFamily.query_bits
end
end G2452
