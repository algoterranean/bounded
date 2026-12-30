import LivePhysical3029
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PaperII.NativeStateSix2949
open ATG.TwoSorted PaperI.Native PaperI.NativeSATCode
set_option maxHeartbeats 3000000

-- Exactly the actual code row fields for rewind, independent of a.
theorem rewindMetaBlank3029(a:Nat):
    liveDest3029 2 a 0=3∧liveActions3029 2 a 0=[0,0,0,0,0,1,1,1,1,1,1]:=by
  constructor <;> rfl

theorem rewindMetaNonblank3029(a w:Nat)(hw:0<w)(hw3:w<3):
    liveDest3029 2 a w=2∧liveActions3029 2 a w=[w,0,0,0,0,1,0,1,1,1,1]:=by
  have hw':w=1∨w=2:=by omega
  rcases hw' with rfl|rfl <;> exact ⟨rfl,rfl⟩

#print axioms rewindMetaBlank3029
#print axioms rewindMetaNonblank3029
end ATG.PAResearch.L2781
