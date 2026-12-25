import PaperIVSeries1083ArenaComplete

namespace ATG.PaperIVSeries1084
open ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1081.Literal
set_option maxHeartbeats 4000000

theorem packed_ref_marker (l n:Nat) :
    bitAt (packedReference l n) ((packedReference l n).length-1) :=by
  have hn : packedReference l n ≠ [] :=by
    intro h
    have hlen:=packedReference_actual_length l n
    rw [h] at hlen
    simp at hlen
  have hb:=last_bit_of_canon _ (packedReference_canonical l n) hn
  unfold bitAt rawBit at *
  simpa only [List.getD_eq_getElem?_getD] using hb

#print axioms packed_ref_marker
end ATG.PaperIVSeries1084
