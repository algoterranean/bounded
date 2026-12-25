import PaperIIPCMTablesInit
import PaperIIPCMTablesTail
/-! Actual table tail in the same native search phase compilation: rewind
the original physical input head, append exactly the list's nested markers
using actual original input symbols, append the WRep outer marker, and
reach the literal accepting state. Neither a supplied count nor a fabricated
output word enters the transition table. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMTablesTailFull
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMCutoff (iter iter_add)

def rewindSpec:Spec where
  q:=1
  action:=fun _ a w v=>if a=0 then ⟨1,1,w,1,v,1,0⟩ else ⟨0,0,w,1,v,1,0⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;split <;> simp [hw,hv]
def emitSpec:Spec where
  q:=1
  action:=fun _ a w v=>if a=3 then ⟨1,1,w,1,v,1,2⟩ else ⟨0,2,w,1,v,1,2⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;split <;> simp [hw,hv]
def markSpec:Spec where
  q:=1
  action:=fun _ _ w v=>⟨1,1,w,1,v,1,2⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]
def rewindPhase (M:Bool):Phase:=(rewindSpec,M)
def emitPhase (M:Bool):Phase:=(emitSpec,M)
def markPhase (M:Bool):Phase:=(markSpec,M)
def phases (M:Bool):List Phase:=[rewindPhase M,emitPhase M,markPhase M]

theorem rewindRun (X:Word) (T h k l:Nat) (A B:List Nat) (out:Word)
    (hh:h≤X.length+1) (gA:Good A) (gB:Good B) :
    run rewindSpec X (cfg T 0 h k l A B out) (h+1)=cfg T rewindSpec.q 0 k l A B out := by
  induction h with
  | zero=>
    change step .search (some (code rewindSpec)) X (cfg T 0 0 k l A B out)=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ gA) (read_good _ _ gB)]
    simp [rewindSpec,inputSymbol,moveInput,moveHead,appendAction]
  | succ h ih=>
    have ha:inputSymbol X (h+1)≠0:=by
      simp [inputSymbol]
      split <;> omega
    have hstep:step .search (some (code rewindSpec)) X (cfg T 0 (h+1) k l A B out)=cfg T 0 h k l A B out:=by
      rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ gA) (read_good _ _ gB)]
      simp [rewindSpec,ha,moveInput,moveHead,Nat.min_eq_right (show h≤X.length+1 by omega),appendAction]
    unfold run
    rw [show h+1+1=1+(h+1) by omega,iter_add]
    change iter (step .search (some (code rewindSpec)) X) (step .search (some (code rewindSpec)) X (cfg T 0 (h+1) k l A B out)) (h+1)=_
    rw [hstep]
    exact ih (by omega)

theorem emit_code : code emitSpec=PCMTablesTail.code := by
  unfold code PCMTablesTail.code emitSpec
  congr 1

theorem emitRun (X:Word) (T k l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) :
    run emitSpec X (cfg T 0 0 k l A B out) (X.length+2)=
      cfg T emitSpec.q (X.length+1) k l A B (out++List.replicate (X.length+2) true) := by
  unfold run
  rw [emit_code]
  exact PCMTablesTail.exact_tail X k l A B out gA gB

theorem markRun (X:Word) (T h k l:Nat) (A B:List Nat) (out:Word)
    (hh:h≤X.length+1) (gA:Good A) (gB:Good B) :
    run markSpec X (cfg T 0 h k l A B out) 1=cfg T markSpec.q h k l A B (mark out) := by
  change step .search (some (code markSpec)) X (cfg T 0 h k l A B out)=_
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ gA) (read_good _ _ gB)]
  simp [markSpec,moveInput,moveHead,hh,appendAction,mark]

theorem tailSegment (pre:List Phase) (M:Bool) (X:Word)
    (T k l:Nat) (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B) :
    ∃ t≤2*X.length+6,
      iter (step .search (some (code (spec (pre++phases M)))) X)
        (cfg2 M T (offset pre) (X.length+1) k l A B out) t=
      cfg2 M T (PCMNativePhaseList.width (pre++phases M)) (X.length+1) k l A B
        (mark (out++List.replicate (X.length+2) true)) := by
  let p:=rewindPhase M
  let q:=emitPhase M
  let r:=markPhase M
  let pre1:=pre++[p]
  let pre2:=pre1++[q]
  let pre3:=pre2++[r]
  let full:=pre++phases M
  let out':=out++List.replicate (X.length+2) true
  obtain ⟨u,hu,hU⟩:=transfer pre p [q,r] X T (X.length+1) k l (X.length+1+1) 0 k l
    A B A B out out gA gB (rewindRun X T (X.length+1) k l A B out (by omega) gA gB)
  obtain ⟨v,hv,hV⟩:=transfer pre1 q [r] X T 0 k l (X.length+2) (X.length+1) k l
    A B A B out out' gA gB (emitRun X T k l A B out gA gB)
  obtain ⟨w,hw,hW⟩:=transfer pre2 r [] X T (X.length+1) k l 1 (X.length+1) k l
    A B A B out' (mark out') gA gB (markRun X T (X.length+1) k l A B out' (by omega) gA gB)
  let G:=step .search (some (code (spec full))) X
  have hU':iter G (cfg2 M T (offset pre) (X.length+1) k l A B out) u=
      cfg2 M T (offset pre1) 0 k l A B out:=by simpa [G,full,phases,p,q,r,pre1,List.append_assoc] using hU
  have hV':iter G (cfg2 M T (offset pre1) 0 k l A B out) v=
      cfg2 M T (offset pre2) (X.length+1) k l A B out':=by simpa [G,full,phases,p,q,r,pre1,pre2,List.append_assoc] using hV
  have hW':iter G (cfg2 M T (offset pre2) (X.length+1) k l A B out') w=
      cfg2 M T (offset full) (X.length+1) k l A B (mark out'):=by
    simpa [G,full,phases,p,q,r,pre1,pre2,pre3,List.append_assoc] using hW
  have hStep:G (cfg2 M T (offset full) (X.length+1) k l A B (mark out'))=
      cfg2 M T (PCMNativePhaseList.width full) (X.length+1) k l A B (mark out'):=by
    have hq:offset full<(spec full).q:=by
      have he:=PCMNativePhaseList.width_append full []
      simp only [List.append_nil,PCMNativePhaseList.width] at he
      change offset full<PCMNativePhaseList.width full
      omega
    have hact:∀ a w v, (spec full).action (offset full) a w v=
        ⟨PCMNativePhaseList.width full,1,w,1,v,1,0⟩:=by
      intro a w v
      change PCMNativePhaseList.action full (offset full) a w v=_
      have he:=PCMNativePhaseList.action_append full [] 0 a w v
      have hw:=PCMNativePhaseList.width_append full []
      simp [PCMNativePhaseList.action,PCMNativePhaseList.shift,PCMNativePhaseList.width] at he hw
      rw [he,hw]
    cases M
    · change step .search (some (code (spec full))) X (cfg T (offset full) (X.length+1) k l A B (mark out'))=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB),hact]
      simp [cfg2,moveInput,moveHead,appendAction]
    · change step .search (some (code (spec full))) X (cfg T (offset full) (X.length+1) l k B A (mark out'))=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gB) (read_good _ _ gA),hact]
      simp [cfg2,moveInput,moveHead,appendAction]
  refine ⟨u+v+w+1,by omega,?_⟩
  change iter G _ _=_
  rw [iter,iter_add,iter_add,hU',hV',hW',hStep]
#print axioms rewindRun
#print axioms emit_code
#print axioms emitRun
#print axioms markRun
#print axioms tailSegment
end ATG.PaperII.PCMTablesTailFull
