import PaperIIPCMRunSearchFull

/-! Small executable native controls. The full generated stopped source
wrapper has a deliberately large finite table, so controls below exercise
its two genuinely executable component tables: source buffering and the
actual combined post-terminal search suffix. The suffix fixture has
nonempty buffered raw output and data trit 2 in both skipped sectors.
Test both physical tape orientations and failure suppression. -/
namespace ATG.PaperII.PCMRunSearchControls
open PaperI.Native PCMClocked
open PCMFiveSector (offset)
open PCMVirtualSector (cell flag)
open PCMCutoff (iter)

def source (mode : Nat) : PCMSearchTwin.Spec where
  q:=3
  action s _ w v :=
    if s=0 then ⟨1,1,w,1,v,1,2⟩
    else if s=1 then
      if mode=1 then ⟨4,1,w,1,v,1,1⟩
      else if mode=2 then ⟨3,1,w,1,v,1,1⟩
      else ⟨2,1,w,1,v,1,1⟩
    else ⟨3,1,w,1,v,1,2⟩
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    split
    · simp [hw,hv]
    · split
      · split
        · simp [hw,hv]
        · split <;> simp [hw,hv]
      · simp [hw,hv]

-- Source exact clock d=1 (base |F|+2); output is nonempty even on
-- failure/timeout, but ordinary source evaluator returns empty there.
def sourceCheck (mode : Nat) (F : Word) : Nat × Word × List Nat × Word :=
  let P:=source mode
  let L:=F.length+2
  let c:=PCMSearchBuffer.srun P F L L
  let z:=PCMSearchBuffer.drun P F L L
  (c.state,c.output,z.workCells.getD 2 [],searchValue (PCMSearchTwin.routine P 0) (mark F))

-- Small actual native combined suffix table descriptor; its initial
-- source phase is intentionally irrelevant because the fixture starts
-- at the actual source terminal states. All suffix microsteps are actual.
def tiny : PCMDecisionTwin.Spec where
  q:=1
  action _ _ w v:=⟨1,1,w,1,v,1⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]

def fixture (L T : Nat) (out : Word) : List Nat :=
  let b:=offset 0 L 2
  let A:=PCMInitPacked.blankPack T L 5
  let A:=A.set (cell (offset 0 L 0) 0) 2
  let A:=A.set (cell (offset 0 L 1) 1) 2
  let A:=(A.set (flag b 0) 0).set (flag b out.length) 1
  out.zipIdx.foldl (fun A pair=>A.set (cell b pair.2) (PCMSearchBuffer.digit pair.1)) A

def suffixCheck (M yes : Bool) (out : Word) : Nat × Word × Nat × Nat :=
  let L:=out.length+1
  let T:=offset 0 L 5+2
  let A:=fixture L T out
  let B:=PCMRight.tape T L
  let s:=if yes then tiny.q else tiny.q+1
  let P:=PCMSearchWrapper.spec tiny M
  let c:=PCMSearchPhase.cfg2 M T s 0 0 1 A B []
  let z:=iter (step .search (some (PCMSearchTwin.code P)) []) c (4*L+2*out.length+15)
  (z.state,z.output,z.workHeads.getD 0 0,z.workHeads.getD 1 0)

#eval sourceCheck 0 []           -- old timeout with actual [true,false] buffer
#eval sourceCheck 1 []           -- old reject with actual [true,false] buffer
#eval sourceCheck 2 []           -- accepts exactly at cutoff
#eval sourceCheck 0 [true]       -- accepts exactly at the longer cutoff
#eval suffixCheck false true [true,false,true]
#eval suffixCheck true true [true,false,true]
#eval suffixCheck false false [true,false,true]
#eval suffixCheck true false [true,false,true]
#eval suffixCheck false true []
#eval suffixCheck true true []

end ATG.PaperII.PCMRunSearchControls
