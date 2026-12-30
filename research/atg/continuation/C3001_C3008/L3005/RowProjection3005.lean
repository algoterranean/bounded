import NativeStateSix2949
namespace ATG.PaperII.NativeStateSix2949
open PaperI.NativeSATCode PaperI.Native ATG.PaperII.PCMDecisionCounter
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def carryIndex3005(a:Nat):Nat:=6*972+(a*243+2*81)

-- Prove list indexing with symbolic machine q, never expand its
-- 64,152-element literal transition table during elaboration.
theorem symbolicRow3005(P:Spec)(r:Nat)(hr:r<P.q*972):
    (code P).rows.getD r (defaultRow (code P).q)=
      row P (r/972) (r%972/243) (r%972%243/81):=by
  unfold code
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hr,Option.map_some,Option.getD_some]

theorem indexBound3005(a:Nat)(ha:a<4):carryIndex3005 a<nativeCode.rows.length:=by
  rw [native_legal.2.1,show nativeCode.q=66 from rfl,decision_scans]
  unfold carryIndex3005
  omega

theorem rowExact3005(a:Nat)(ha:a<4):
    nativeCode.rows.getD (carryIndex3005 a) (defaultRow nativeCode.q)=
      ⟨6,[1,0,0,0,0,1,2,1,1,1,1]⟩:=by
  have hb:carryIndex3005 a<spec.q*972:=by
    change carryIndex3005 a<66*972
    unfold carryIndex3005
    omega
  rw [nativeCode,symbolicRow3005 spec _ hb]
  have h1:carryIndex3005 a/972=6:=by unfold carryIndex3005;omega
  have h2:carryIndex3005 a%972/243=a:=by unfold carryIndex3005;omega
  have h3:carryIndex3005 a%972%243/81=2:=by unfold carryIndex3005;omega
  rw [h1,h2,h3]
  unfold row
  change (let r:=PaperI.NativeSATCode.action 6 a 2; (⟨r.dest,[r.write,0,0,0,0,r.inputMove,r.workMove,1,1,1,1]⟩ : Row))=_
  rw [state6True2949]

#print axioms symbolicRow3005
#print axioms indexBound3005
#print axioms rowExact3005
end ATG.PaperII.NativeStateSix2949
