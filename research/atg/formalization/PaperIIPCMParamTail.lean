import PaperIIPCMParamInit
import PaperIITraceRowRegion
/-! Exact parameterized table tail: the native scanner silently
repositions the true external input cursor using a destructive work
counter, then emits only the right field's markers. The count is the
number of remaining actual input symbols, not total pair length. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMParamTail
open PaperI.Native PCMSearchTwin
open PCMNativePhaseList (Phase offset spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add iter_shift)
open PCMParamPrefix (leftPrefix bits)

def rewindPhase (M:Bool):Phase:=PCMTablesTailFull.rewindPhase M
def cursorPhase (M:Bool):Phase:=(PCMParamPrefix.spec false,M)
def emitPhase (M:Bool):Phase:=PCMTablesTailFull.emitPhase M
def markPhase (M:Bool):Phase:=PCMTablesTailFull.markPhase M
def phases (M:Bool):List Phase:=[rewindPhase M,cursorPhase M,emitPhase M,markPhase M,markPhase M]

theorem suffix_tick (X:Word) (T h k l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hh:0<h) (hX:h≤X.length):
    step .search (some (code PCMTablesTailFull.emitSpec)) X (cfg T 0 h k l A B out)=
      cfg T 0 (h+1) k l A B (out++[true]) := by
  have ha:inputSymbol X h≠3:=by
    unfold inputSymbol
    rw [if_neg (by omega),if_pos hX]
    cases X.getD (h-1) false <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ gA) (read_good _ _ gB)]
  simp [PCMTablesTailFull.emitSpec,ha,moveInput,moveHead,Nat.min_eq_right (show h+1≤X.length+1 by omega),appendAction]

theorem suffix_stop (X:Word) (T k l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B):
    step .search (some (code PCMTablesTailFull.emitSpec)) X (cfg T 0 (X.length+1) k l A B out)=
      cfg T 1 (X.length+1) k l A B (out++[true]) := by
  have ha:inputSymbol X (X.length+1)=3:=by unfold inputSymbol;rw [if_neg (by omega),if_neg (by omega)]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ gA) (read_good _ _ gB)]
  simp [PCMTablesTailFull.emitSpec,ha,moveInput,moveHead,appendAction]

theorem suffix_run (X:Word) (T m k l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hm:m≤X.length):
    run PCMTablesTailFull.emitSpec X (cfg T 0 (X.length+1-m) k l A B out) (m+1)=
      cfg T PCMTablesTailFull.emitSpec.q (X.length+1) k l A B (out++List.replicate (m+1) true) := by
  induction m generalizing out with
  | zero=>
    simpa [run,iter,PCMTablesTailFull.emitSpec] using suffix_stop X T k l A B out gA gB
  | succ m ih=>
    let h:=X.length+1-(m+1)
    have ht:=suffix_tick X T h k l A B out gA gB (by omega) (by omega)
    have he:h+1=X.length+1-m:=by omega
    unfold run
    rw [iter_shift,ht,he]
    simpa [run,List.replicate_succ,List.append_assoc] using ih (out++[true]) (by omega)

theorem tailSegment (pre:List Phase) (M:Bool) (x u:Word) (T l:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B) (hCap:x.length<A.length):
    let X:=leftPrefix x++u
    ∃ t C,t≤2*X.length+8 ∧ Good C ∧
      iter (step .search (some (code (spec (pre++phases M)))) X)
        (cfg2 M T (offset pre) (X.length+1) 0 l A B out) t=
        cfg2 M T (PCMNativePhaseList.width (pre++phases M)) (X.length+1) 0 l C B
          (mark (out++List.replicate (u.length+2) true)) := by
  intro X
  let V:=leftPrefix x
  let p:=rewindPhase M
  let q:=cursorPhase M
  let r:=emitPhase M
  let s:=markPhase M
  let pre1:=pre++[p]
  let pre2:=pre1++[q]
  let pre3:=pre2++[r]
  let pre4:=pre3++[s]
  let full:=pre++phases M
  let out':=out++List.replicate (u.length+1) true
  let out'':=mark out'
  have hX:X.length=V.length+u.length:=by simp [X,V]
  have hV:V.length+1=X.length+1-u.length:=by omega
  have hR:=PCMTablesTailFull.rewindRun X T (X.length+1) 0 l A B out (by omega) gA gB
  obtain ⟨a,ha,hA⟩:=transfer pre p [q,r,s,s] X T (X.length+1) 0 l (X.length+2) 0 0 l
    A B A B out out gA gB hR
  obtain ⟨C,gC,hC,hCursor⟩:=PCMParamPrefix.full_run false x u T l A B out gA gB hCap
  have hCursor':run q.1 X (cfg T 0 0 0 l A B out) (2*x.length+3)=cfg T q.1.q (V.length+1) 0 l C B out:=by
    simpa [q,cursorPhase,X,V,PCMParamPrefix.bits] using hCursor
  obtain ⟨b,hb,hB⟩:=transfer pre1 q [r,s,s] X T 0 0 l (2*x.length+3) (V.length+1) 0 l
    A B C B out out gA gB hCursor'
  have hEmit:run r.1 X (cfg T 0 (V.length+1) 0 l C B out) (u.length+1)=
      cfg T r.1.q (X.length+1) 0 l C B out':=by
    rw [hV]
    exact suffix_run X T u.length 0 l C B out gC gB (by omega)
  obtain ⟨c,hc,hC'⟩:=transfer pre2 r [s,s] X T (V.length+1) 0 l (u.length+1) (X.length+1) 0 l
    C B C B out out' gC gB hEmit
  obtain ⟨e,he,hE⟩:=transfer pre3 s [s] X T (X.length+1) 0 l 1 (X.length+1) 0 l
    C B C B out' out'' gC gB (PCMTablesTailFull.markRun X T (X.length+1) 0 l C B out' (by omega) gC gB)
  obtain ⟨f,hf,hF⟩:=transfer pre4 s [] X T (X.length+1) 0 l 1 (X.length+1) 0 l
    C B C B out'' (mark out'') gC gB (PCMTablesTailFull.markRun X T (X.length+1) 0 l C B out'' (by omega) gC gB)
  let G:=step .search (some (code (spec full))) X
  have hA':iter G (cfg2 M T (offset pre) (X.length+1) 0 l A B out) a=
      cfg2 M T (offset pre1) 0 0 l A B out:=by
    simpa [G,full,phases,p,q,r,s,pre1,List.append_assoc] using hA
  have hB':iter G (cfg2 M T (offset pre1) 0 0 l A B out) b=
      cfg2 M T (offset pre2) (V.length+1) 0 l C B out:=by
    simpa [G,full,phases,p,q,r,s,pre1,pre2,List.append_assoc] using hB
  have hC'':iter G (cfg2 M T (offset pre2) (V.length+1) 0 l C B out) c=
      cfg2 M T (offset pre3) (X.length+1) 0 l C B out':=by
    simpa [G,full,phases,p,q,r,s,pre1,pre2,pre3,List.append_assoc] using hC'
  have hE':iter G (cfg2 M T (offset pre3) (X.length+1) 0 l C B out') e=
      cfg2 M T (offset pre4) (X.length+1) 0 l C B out'':=by
    simpa [G,full,phases,p,q,r,s,pre1,pre2,pre3,pre4,List.append_assoc] using hE
  have hF':iter G (cfg2 M T (offset pre4) (X.length+1) 0 l C B out'') f=
      cfg2 M T (offset full) (X.length+1) 0 l C B (mark out''):=by
    simpa [G,full,phases,p,q,r,s,pre1,pre2,pre3,pre4,List.append_assoc] using hF
  have hStep:G (cfg2 M T (offset full) (X.length+1) 0 l C B (mark out''))=
      cfg2 M T (PCMNativePhaseList.width full) (X.length+1) 0 l C B (mark out''):=by
    have hq:offset full<(spec full).q:=by
      change offset full<PCMNativePhaseList.width full
      rw [TraceRowRegion.width_short];omega
    have hact:∀ a w v,(spec full).action (offset full) a w v=
        ⟨PCMNativePhaseList.width full,1,w,1,v,1,0⟩:=by
      intro a w v
      change PCMNativePhaseList.action full (offset full) a w v=_
      rw [TraceRowRegion.final_action,TraceRowRegion.width_short]
    cases M
    · change step .search (some (code (spec full))) X (cfg T (offset full) (X.length+1) 0 l C B (mark out''))=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gC) (read_good _ _ gB),hact]
      simp [cfg2,moveInput,moveHead,appendAction]
    · change step .search (some (code (spec full))) X (cfg T (offset full) (X.length+1) l 0 B C (mark out''))=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gB) (read_good _ _ gC),hact]
      simp [cfg2,moveInput,moveHead,appendAction]
  have ho:mark out''=mark (out++List.replicate (u.length+2) true):=by
    simp [out'',out',mark,List.append_assoc,show u.length+2=u.length+1+1 by omega,List.replicate_add]
  refine ⟨a+b+c+e+f+1,C,?_,gC,?_⟩
  · have hVLen:V.length=2*x.length+1:=by simp [V,leftPrefix];omega
    omega
  · change iter G _ _=_
    rw [iter,iter_add,iter_add,iter_add,iter_add,hA',hB',hC'',hE',hF',hStep,ho]
#print axioms suffix_tick
#print axioms suffix_stop
#print axioms suffix_run
#print axioms tailSegment
end ATG.PaperII.PCMParamTail
