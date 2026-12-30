import PaperINativeSATCode
namespace ATG.PaperII.NativeStateSix2949
open PaperI.NativeSATCode PaperI.Native
open ATG.PaperII.PCMDecisionCounter
set_option maxHeartbeats 1000000

-- Exact finite table of the historical reserved code, independent
-- of scanned input symbol. This is not a new transition machine.
theorem state6Blank2949(a:Nat):
    action 6 a 0 = ⟨no,1,0,1⟩:=by
  rfl

theorem state6False2949(a:Nat):
    action 6 a 1 = ⟨2,1,2,0⟩:=by
  rfl

theorem state6True2949(a:Nat):
    action 6 a 2 = ⟨6,1,1,2⟩:=by
  rfl

-- Exhaust all legal scan trits; this is the actual native finite table
-- for state 6, and all three rows are checked, not sampled.
theorem state6All2949(a w:Nat)(hw:w<3):
    action 6 a w =
      (if w=0 then ⟨no,1,0,1⟩ else if w=1 then ⟨2,1,2,0⟩ else ⟨6,1,1,2⟩):=by
  have h:w=0∨w=1∨w=2:=by omega
  rcases h with rfl|rfl|rfl
  · exact state6Blank2949 a
  · exact state6False2949 a
  · exact state6True2949 a

#print axioms state6Blank2949
#print axioms state6False2949
#print axioms state6True2949
#print axioms state6All2949
end ATG.PaperII.NativeStateSix2949
