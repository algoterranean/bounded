import PaperIIPCMIndexGate
import PaperIIPCMIndexSemantics
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMIndexFull
open PaperI.Native PCMKernelClosure ConePack

def lookup (w : Word) : Word := (((decode (right w)).getD [])[(left w).length]?).getD []

theorem lookup_encoded (u : Word) (ls : List Word) :
    lookup (pairRaw u (encode ls))=(ls[u.length]?).getD []:=by
  simp [lookup,left_pair,right_pair,decode_complete]

theorem lookup_exact (w : Word) : PCMIndexGate.selectGated w=lookup w :=by
  cases he:decode (right w) with
  | none=>simp [PCMIndexGate.selectGated,PCMIndexGate.valid,lookup,he]
  | some ls=>
    have hw:=decode_sound (right w) ls he
    have hs:=PCMIndexSemantics.prefScan_encoded ls (left w).length
    simpa [PCMIndexGate.selectGated,PCMIndexGate.valid,PCMIndexGate.selected,PCMIndexGate.wire,lookup,←hw,decode_complete,List.append_assoc] using hs

theorem lookup_rep : WRep lookup :=by
  have h:=PCMIndexGate.selectGated_rep
  have e:PCMIndexGate.selectGated=lookup:=funext lookup_exact
  rw [e] at h
  exact h

/-- Actual lookup followed by test for singleton true; this is the
literal supplied membership-table operation used by permitKernel,
with default false for missing or malformed data. -/
def boolAt (w : Word) : Bool := lookup w==[true]
theorem boolAt_rep : BRep boolAt :=
  PCMBooleanComp.boolComp (PCMRecordLocal.eqConst [true]) lookup (PCMRecordLocal.eqConst_rep [true]) lookup_rep

theorem boolAt_encoded (u : Word) (ls : List Word) :
    boolAt (pairRaw u (encode ls))=((ls[u.length]?).getD []==[true]) :=by
  simp [boolAt,lookup_encoded]

#print axioms lookup_rep
#print axioms lookup_exact
#print axioms boolAt_rep
end ATG.PaperII.PCMIndexFull
