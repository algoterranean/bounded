import PaperI
import PaperIRawSearchVerify
namespace D2778
open PaperI.Native ATG.PaperII
-- Actual historical two-tape search packet; include the final
-- output of the very checked chain, not the candidate assignment.
theorem checked_success_packet {E F : Bits} {C : Code} {τ d : Nat}
    {cs : List Config}
    (hp : parseMarked .search E=some C)
    (hc : checkRows .search (some C) F τ cs=true)
    (ht : 1≤τ) (htime : τ≤2^d)
    (hs : (cs.getD τ (initial .search (some C) τ)).state=C.q)
    (hv : RawParser.verify (mark F)
       (mark (cs.getD τ (initial .search (some C) τ)).output)=true) :
    ∃ Z W : Bits,
      Z=packTrace .search C.q F.length τ (rankRows C.q)
         (cs.map (encodeWire .search C.q F.length τ)) ∧
      checkPackedTrace .search E (mark F) τ Z=true ∧
      checkPackedClock (F.length+2) τ d W=true ∧
      Z.length≤21*(E.length+(mark F).length+τ+4)^2 ∧
      W.length=(d+1)*(τ+1)+1 ∧
      (cs.getD τ (initial .search (some C) τ)).state=C.q ∧
      RawParser.verify (mark F)
       (mark (cs.getD τ (initial .search (some C) τ)).output)=true := by
  let Z:=packTrace .search C.q F.length τ (rankRows C.q)
         (cs.map (encodeWire .search C.q F.length τ))
  have hz : checkPackedTrace .search E (mark F) τ Z=true :=
    checked_packed_roundtrip_valid hp hc
  have hthin : τ≤(F.length+2)^d := Nat.le_trans htime (Nat.pow_le_pow_left (by omega) d)
  obtain ⟨W,hw⟩ := packedClock_exists (by omega : 1≤F.length+2) ht hthin
  exact ⟨Z,W,rfl,hz,hw,checked_packed_length_bound hz,packedClock_length hw,hs,hv⟩
#print axioms checked_success_packet
end D2778
