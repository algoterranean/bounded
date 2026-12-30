import PhysicalTable3005
namespace ATG.PaperII.NativeStateSix2949
open PaperI.NativeSATCode PaperI.Native ATG.PaperII.PCMDecisionCounter
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def branchIndex3013(a w:Nat):Nat:=6*972+(a*243+w*81)
def branchDest3013(w:Nat):Nat:=if w=0 then 67 else if w=1 then 2 else 6
def branchActions3013(w:Nat):List Nat:=
  if w=0 then [0,0,0,0,0,1,1,1,1,1,1]
  else if w=1 then [2,0,0,0,0,1,0,1,1,1,1]
  else [1,0,0,0,0,1,2,1,1,1,1]

theorem branchBound3013(a w:Nat)(ha:a<4)(hw:w<3):branchIndex3013 a w<nativeCode.rows.length:=by
  rw [native_legal.2.1,show nativeCode.q=66 from rfl,decision_scans]
  unfold branchIndex3013
  omega

theorem branchRow3013(a w:Nat)(ha:a<4)(hw:w<3):
    nativeCode.rows.getD (branchIndex3013 a w) (defaultRow nativeCode.q)=
      ⟨branchDest3013 w,branchActions3013 w⟩:=by
  have hb:branchIndex3013 a w<spec.q*972:=by
    change branchIndex3013 a w<66*972
    unfold branchIndex3013
    omega
  rw [nativeCode,symbolicRow3005 spec _ hb]
  have h1:branchIndex3013 a w/972=6:=by unfold branchIndex3013;omega
  have h2:branchIndex3013 a w%972/243=a:=by unfold branchIndex3013;omega
  have h3:branchIndex3013 a w%972%243/81=w:=by unfold branchIndex3013;omega
  rw [h1,h2,h3]
  unfold row
  change (let r:=PaperI.NativeSATCode.action 6 a w; (⟨r.dest,[r.write,0,0,0,0,r.inputMove,r.workMove,1,1,1,1]⟩:Row))=_
  have hw':w=0∨w=1∨w=2:=by omega
  rcases hw' with rfl|rfl|rfl
  · rw [state6Blank2949];rfl
  · rw [state6False2949];rfl
  · rw [state6True2949];rfl

theorem branchDestBound3013(w:Nat):branchDest3013 w≤67:=by
  unfold branchDest3013
  split <;> first | decide | (split <;> decide)

#print axioms branchBound3013
#print axioms branchRow3013
#print axioms branchDestBound3013
end ATG.PaperII.NativeStateSix2949
