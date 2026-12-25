import PaperIIPCMTablesGrowFull
/-! Transfer actual verified linear phase segments into the actual cyclic
native table without re-proving physical subroutines. A linear phase-list
run cannot return below a phase boundary once crossed. Each linear fork
dummy advances one actual step past its boundary. Therefore any actual
linear trajectory ending at or before a fork, or starting later, never
executes that fork. Its entire literal transition history is identical
in the cyclic compiler. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMTablesCyclicTransfer
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good)
open PCMNativePhaseList (Phase offset width)
open PCMSearchPhase (cfg2 run)
open PCMCutoff (iter iter_add)
open PCMTablesCyclicLink (full branch again tailStart fork)

theorem linear_floor_action (pre post:List Phase) (s a w v:Nat) (hs:offset pre≤s):
    offset pre≤(PCMNativePhaseList.action (pre++post) s a w v).dest := by
  rw [show s=offset pre+(s-offset pre) by omega,PCMNativePhaseList.action_append]
  simp [PCMNativePhaseList.shift]

theorem linear_floor_step (pre post:List Phase) (X:Word) (T s h k l:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B) (hs:offset pre≤s) :
    offset pre≤(step .search (some (code (PCMNativePhaseList.spec (pre++post)))) X
      (cfg T s h k l A B out)).state := by
  let P:=PCMNativePhaseList.spec (pre++post)
  change offset pre≤(step .search (some (code P)) X (cfg T s h k l A B out)).state
  by_cases hl:s<P.q
  · rw [step_live _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)]
    exact linear_floor_action pre post s _ _ _ hs
  · rw [terminal_frozen (show (code P).q≤(cfg T s h k l A B out).state by exact Nat.le_of_not_gt hl)]
    exact hs

theorem linear_floor_run (pre post:List Phase) (X:Word) (T s h k l n:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B) (hs:offset pre≤s) :
    offset pre≤(run (PCMNativePhaseList.spec (pre++post)) X (cfg T s h k l A B out) n).state := by
  induction n with
  | zero=>exact hs
  | succ n ih=>
    obtain ⟨v,x,j,m,C,D,o,he,hC,hD⟩:=PCMSearchPhase.shape _ X T s h k l A B out n gA gB
    rw [he] at ih
    change offset pre≤(step .search (some (code (PCMNativePhaseList.spec (pre++post)))) X
      (run (PCMNativePhaseList.spec (pre++post)) X (cfg T s h k l A B out) n)).state
    rw [he]
    exact linear_floor_step pre post X T v x j m C D o hC hD ih

theorem fork_linear (pre post:List Phase) (X:Word) (T h k l:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B) :
    (step .search (some (code (PCMNativePhaseList.spec (pre++fork::post)))) X
      (cfg T (offset pre) h k l A B out)).state=offset (pre++[fork]) := by
  let P:=PCMNativePhaseList.spec (pre++fork::post)
  have hs:offset pre<P.q:=by
    change offset pre<PCMNativePhaseList.width (pre++fork::post)
    rw [PCMNativePhaseList.width_append]
    have h:=PCMNativePhaseList.width_pos (fork::post)
    omega
  change (step .search (some (code P)) X (cfg T (offset pre) h k l A B out)).state=_
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  change (PCMNativePhaseList.action (pre++fork::post) (offset pre) _ _ _).dest=_
  rw [show offset pre=offset pre+0 by omega,PCMNativePhaseList.action_append]
  simp [PCMNativePhaseList.action,PCMNativePhaseList.phaseAction,PCMNativePhaseList.shift,fork,
    PCMTablesCyclicLink.noop,PCMSearchPhase.embed,PCMNativePhaseList.offset_append,offset]

/-- The two linear dummy forks are strict one-step barriers. If a run
ends no later than one fork, it cannot have executed that fork earlier. -/
theorem avoid_fork (pre post:List Phase) (X:Word) (T s h k l n:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B)
    (hend:(run (PCMNativePhaseList.spec (pre++fork::post)) X (cfg T s h k l A B out) n).state≤offset pre) :
    ∀ j<n,(run (PCMNativePhaseList.spec (pre++fork::post)) X (cfg T s h k l A B out) j).state≠offset pre := by
  intro j hj he
  let P:=PCMNativePhaseList.spec (pre++fork::post)
  obtain ⟨v,x,j',m,C,D,o,hr,hC,hD⟩:=PCMSearchPhase.shape P X T s h k l A B out j gA gB
  change (run P X (cfg T s h k l A B out) j).state=offset pre at he
  rw [hr] at he
  change v=offset pre at he
  subst v
  have hs:=fork_linear pre post X T x j' m C D o hC hD
  have hs':(run P X (cfg T s h k l A B out) (j+1)).state=offset (pre++[fork]) := by
    change (step .search (some (code P)) X (run P X (cfg T s h k l A B out) j)).state=_
    rw [hr];exact hs
  obtain ⟨v',x',k',l',C',D',o',hr',hC',hD'⟩:=PCMSearchPhase.shape P X T s h k l A B out (j+1) gA gB
  rw [hr'] at hs'
  change v'=offset (pre++[fork]) at hs'
  have hf:pre++fork::post=(pre++[fork])++post:=by simp [List.append_assoc]
  have hf2:=linear_floor_run (pre++[fork]) post X T v' x' k' l' (n-(j+1)) C' D' o' hC' hD' (by omega)
  rw [←hf] at hf2
  change (run P X (cfg T s h k l A B out) n).state≤offset pre at hend
  unfold run at hend
  rw [show n=(j+1)+(n-(j+1)) by omega,iter_add] at hend
  change (iter _ (run P X (cfg T s h k l A B out) (j+1)) _).state≤_ at hend
  rw [hr'] at hend
  unfold run at hf2
  have hh:offset (pre++[fork])=offset pre+1:=by rw [PCMNativePhaseList.offset_append];rfl
  change offset (pre++[fork])≤(iter (step .search (some (code P)) X) (cfg T v' x' k' l' C' D' o') (n-(j+1))).state at hf2
  omega

theorem avoid_after (pre post:List Phase) (X:Word) (T s h k l n:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B) (hs:offset pre+1≤s) :
    ∀ j<n,(run (PCMNativePhaseList.spec (pre++fork::post)) X (cfg T s h k l A B out) j).state≠offset pre := by
  intro j hj
  have hOff:offset (pre++[fork])=offset pre+1:=by rw [PCMNativePhaseList.offset_append];rfl
  have hh:=linear_floor_run (pre++[fork]) post X T s h k l j A B out gA gB (by omega)
  rw [show (pre++[fork])++post=pre++fork::post by simp [List.append_assoc]] at hh
  omega

theorem same_step (pre body grow tail:List Phase) (X:Word) (T s h k l:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B)
    (hb:s≠branch pre body) (hg:s≠again pre body grow) :
    step .search (some (code (PCMTablesCyclicLink.spec pre body grow tail))) X (cfg T s h k l A B out)=
    step .search (some (code (PCMNativePhaseList.spec (full pre body grow tail)))) X (cfg T s h k l A B out) := by
  let Q:=PCMNativePhaseList.spec (full pre body grow tail)
  let P:=PCMTablesCyclicLink.spec pre body grow tail
  have hq:P.q=Q.q:=rfl
  change step .search (some (code P)) X (cfg T s h k l A B out)=step .search (some (code Q)) X (cfg T s h k l A B out)
  by_cases hs:s<Q.q
  · rw [step_live _ _ _ _ _ _ _ _ _ _ (by rwa [hq]) (read_good _ _ gA) (read_good _ _ gB),
      step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
    simp [P,Q,PCMTablesCyclicLink.spec,PCMTablesCyclicLink.action,hb,hg,PCMNativePhaseList.spec]
  · rw [terminal_frozen (show (code P).q≤(cfg T s h k l A B out).state by change P.q≤s;rw [hq];omega),
      terminal_frozen (show (code Q).q≤(cfg T s h k l A B out).state by exact Nat.le_of_not_gt hs)]

theorem same_run (pre body grow tail:List Phase) (X:Word) (T s h k l n:Nat)
    (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B)
    (safe:∀ j<n,let v:=(run (PCMNativePhaseList.spec (full pre body grow tail)) X (cfg T s h k l A B out) j).state;
      v≠branch pre body∧v≠again pre body grow) :
    run (PCMTablesCyclicLink.spec pre body grow tail) X (cfg T s h k l A B out) n=
    run (PCMNativePhaseList.spec (full pre body grow tail)) X (cfg T s h k l A B out) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step .search (some (code (PCMTablesCyclicLink.spec pre body grow tail))) X
      (run (PCMTablesCyclicLink.spec pre body grow tail) X (cfg T s h k l A B out) n)=
      step .search (some (code (PCMNativePhaseList.spec (full pre body grow tail)))) X
      (run (PCMNativePhaseList.spec (full pre body grow tail)) X (cfg T s h k l A B out) n)
    rw [ih (fun j hj=>safe j (by omega))]
    obtain ⟨v,x,j,m,C,D,o,he,hC,hD⟩:=PCMSearchPhase.shape _ X T s h k l A B out n gA gB
    obtain ⟨hb,hg⟩:=safe n (by omega)
    rw [he] at hb hg ⊢
    exact same_step pre body grow tail X T v x j m C D o hC hD hb hg
theorem transfer_endpoint (pre body grow tail:List Phase) (M:Bool) (X:Word)
    (T s h k l n v x j m:Nat) (A B C D:List Nat) (out out':Word)
    (gA:Good A) (gB:Good B)
    (h1:branch pre body+1≤s ∨ v≤branch pre body)
    (h2:again pre body grow+1≤s ∨ v≤again pre body grow)
    (hr:run (PCMNativePhaseList.spec (full pre body grow tail)) X (cfg2 M T s h k l A B out) n=
      cfg2 M T v x j m C D out') :
    run (PCMTablesCyclicLink.spec pre body grow tail) X (cfg2 M T s h k l A B out) n=
      cfg2 M T v x j m C D out' := by
  have e1:full pre body grow tail=(pre++body)++fork::(grow++[fork]++tail):=by
    simp [full,List.append_assoc]
  have e2:full pre body grow tail=(pre++body++[fork]++grow)++fork::tail:=by
    simp [full,List.append_assoc]
  have aux (k l:Nat) (A B C D:List Nat) (j m:Nat) (gA:Good A) (gB:Good B)
      (hr:run (PCMNativePhaseList.spec (full pre body grow tail)) X (cfg T s h k l A B out) n=
        cfg T v x j m C D out') :
      run (PCMTablesCyclicLink.spec pre body grow tail) X (cfg T s h k l A B out) n=
        cfg T v x j m C D out' := by
    rw [same_run pre body grow tail X T s h k l n A B out gA gB]
    · exact hr
    · intro z hz
      constructor
      · rw [e1]
        rcases h1 with hs|hv
        · exact avoid_after (pre++body) (grow++[fork]++tail) X T s h k l n A B out gA gB hs z hz
        · rw [e1] at hr
          have hEnd:(run (PCMNativePhaseList.spec ((pre++body)++fork::(grow++[fork]++tail))) X
            (cfg T s h k l A B out) n).state≤offset (pre++body):=by rw [hr];exact hv
          exact avoid_fork (pre++body) (grow++[fork]++tail) X T s h k l n A B out gA gB hEnd z hz
      · rw [e2]
        rcases h2 with hs|hv
        · exact avoid_after (pre++body++[fork]++grow) tail X T s h k l n A B out gA gB hs z hz
        · rw [e2] at hr
          have hEnd:(run (PCMNativePhaseList.spec ((pre++body++[fork]++grow)++fork::tail)) X
            (cfg T s h k l A B out) n).state≤offset (pre++body++[fork]++grow):=by rw [hr];exact hv
          exact avoid_fork (pre++body++[fork]++grow) tail X T s h k l n A B out gA gB hEnd z hz
  cases M
  · exact aux k l A B C D j m gA gB hr
  · exact aux l k B A D C m j gB gA hr

#print axioms linear_floor_action
#print axioms linear_floor_step
#print axioms linear_floor_run
#print axioms fork_linear
#print axioms avoid_fork
#print axioms avoid_after
#print axioms same_step
#print axioms same_run
#print axioms transfer_endpoint
end ATG.PaperII.PCMTablesCyclicTransfer
