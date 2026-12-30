import BranchTable3013
namespace ATG.PaperII.NativeStateSix2949
open PaperI.NativeSATCode PaperI.Native ATG.PaperII.PCMDecisionCounter
set_option maxHeartbeats 3000000

def anyIndex3013(s a w:Nat):Nat:=s*972+(a*243+w*81)

-- Generic exact selected row, for all live states, all input and
-- first-work-tape digits, with the other four work digits zero.
theorem anyRowBound3013(s a w:Nat)(hs:s<66)(ha:a<4)(hw:w<3):
    anyIndex3013 s a w<nativeCode.rows.length:=by
  rw [native_legal.2.1,show nativeCode.q=66 from rfl,decision_scans]
  unfold anyIndex3013
  omega

theorem anyRowExact3013(s a w:Nat)(hs:s<66)(ha:a<4)(hw:w<3):
    nativeCode.rows.getD (anyIndex3013 s a w) (defaultRow nativeCode.q)=row spec s a w:=by
  have hb:anyIndex3013 s a w<spec.q*972:=by
    change anyIndex3013 s a w<66*972
    unfold anyIndex3013
    omega
  rw [nativeCode,symbolicRow3005 spec _ hb]
  have h1:anyIndex3013 s a w/972=s:=by unfold anyIndex3013;omega
  have h2:anyIndex3013 s a w%972/243=a:=by unfold anyIndex3013;omega
  have h3:anyIndex3013 s a w%972%243/81=w:=by unfold anyIndex3013;omega
  rw [h1,h2,h3]

-- Actual rewind instruction rows: nonblank preserves its trit and
-- moves left in state2, blank exits to state3 without changing heads.
theorem rewindBlank3013(a:Nat):action 2 a 0=⟨3,1,0,1⟩:=rfl
theorem rewindFalse3013(a:Nat):action 2 a 1=⟨2,1,1,0⟩:=rfl
theorem rewindTrue3013(a:Nat):action 2 a 2=⟨2,1,2,0⟩:=rfl

#print axioms anyRowBound3013
#print axioms anyRowExact3013
#print axioms rewindBlank3013
#print axioms rewindFalse3013
#print axioms rewindTrue3013
end ATG.PaperII.NativeStateSix2949
