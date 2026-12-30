import FrameLive3037
namespace ATG.PAResearch.L2781
open PaperI.Native PaperI.NativeSATCode
set_option maxHeartbeats 3000000

theorem resetOriginMeta3061:
    liveDest3029 3 0 0=base 0∧liveActions3029 3 0 0=[0,0,0,0,0,2,1,1,1,1,1]:=⟨rfl,rfl⟩

theorem resetLeftMeta3061(a:Nat)(ha:0<a)(ha4:a<4):
    liveDest3029 3 a 0=3∧liveActions3029 3 a 0=[0,0,0,0,0,0,1,1,1,1,1]:=by
  have he:a=1∨a=2∨a=3:=by omega
  rcases he with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

#print axioms resetOriginMeta3061
#print axioms resetLeftMeta3061
end ATG.PAResearch.L2781
