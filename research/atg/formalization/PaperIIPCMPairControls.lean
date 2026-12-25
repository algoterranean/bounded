import PaperIIPCMPairLookahead

/-! Small executable actual 36-row native controls for one-symbol
lookahead. A source emits logical [true,false,true] plus its own
marker, with genuine silent steps; a second source emits only marker.
Both header and data modes use actual native transition tables. -/
namespace ATG.PaperII.PCMPairControls
open PaperI.Native PCMSearchTwin

def patterned : Spec where
  q:=6
  action s _ w v :=
    ⟨s+1,1,w,1,v,1,if s=0 ∨ s=3 then 0 else if s=2 then 1 else 2⟩
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    simp [hw,hv]
    split
    · omega
    · split <;> omega

def emptyField : Spec where
  q:=1
  action _ _ w v:=⟨1,1,w,1,v,1,2⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]

def check (P : Spec) (M : Bool) : Nat × Word × Word :=
  let F:Word:=[false,true]
  let source:=PCMNormalizeSearch.baseRun P F 16 (P.q+1)
  let target:=PCMPairLookahead.runDelay P M F 16 (P.q+1)
  (target.state,source.output,target.output)

#eval check patterned true
#eval check patterned false
#eval check emptyField true
#eval check emptyField false

end ATG.PaperII.PCMPairControls
