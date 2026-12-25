import PaperIIPCMTablesFrameFull
/-! Actual cyclic native phase linker. The branch is a real input-symbol
read, not an external loop counter. The fixed source/body table is reused
at a genuine backward state jump after the grow phase. No unrolling in
the input length, and no arbitrary new transcript. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesCyclicLink
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good)
open PCMNativePhaseList (Phase offset width)
open PCMSearchPhase (cfg2 run RuleAt)
open PCMCutoff (iter iter_add)

def noop : Spec where
  q:=1
  action:=fun _ _ w v=>⟨1,1,w,1,v,1,0⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]
def fork : Phase := (noop,false)
def full (pre body grow tail:List Phase):List Phase:=
  pre++body++[fork]++grow++[fork]++tail
def branch (pre body:List Phase):Nat:=offset (pre++body)
def again (pre body grow:List Phase):Nat:=offset (pre++body++[fork]++grow)
def tailStart (pre body grow:List Phase):Nat:=offset (pre++body++[fork]++grow++[fork])
def action (pre body grow tail:List Phase) (s a w v:Nat):Action:=
  if s=branch pre body then
    if a=3 then ⟨tailStart pre body grow,1,w,1,v,1,0⟩
    else ⟨s+1,2,w,1,v,1,0⟩
  else if s=again pre body grow then ⟨offset pre,1,w,1,v,1,0⟩
  else PCMNativePhaseList.action (full pre body grow tail) s a w v
theorem branch_again (pre body grow:List Phase):branch pre body<again pre body grow := by
  simp only [branch,again,PCMNativePhaseList.offset_append,offset,fork,noop]
  omega
theorem tail_eq (pre body grow:List Phase):tailStart pre body grow=again pre body grow+1 := by
  unfold tailStart again
  rw [PCMNativePhaseList.offset_append]
  rfl
theorem full_width (pre body grow tail:List Phase):width (full pre body grow tail)=tailStart pre body grow+width tail :=by
  exact PCMNativePhaseList.width_append _ _
def spec (pre body grow tail:List Phase):Spec where
  q:=width (full pre body grow tail)
  action:=action pre body grow tail
  pos:=PCMNativePhaseList.width_pos _
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    have hW:=full_width pre body grow tail
    have hT:=PCMNativePhaseList.width_pos tail
    split
    · split
      · simp [hw,hv];omega
      · simp [hw,hv];omega
    · split
      · simp [hw,hv]
        have h:=branch_again pre body grow
        have he:offset pre≤branch pre body:=by unfold branch;rw [PCMNativePhaseList.offset_append];omega
        rw [tail_eq] at hW
        omega
      · exact PCMNativePhaseList.action_legal _ _ _ _ _ hs ha hw hv

/-- Every ordinary phase whose live region avoids the two explicit branch
states is identical to the verified finite phase-list compiler. -/
theorem phase_at (pre body grow tail before after:List Phase) (p:Phase)
    (he:full pre body grow tail=before++p::after)
    (h1:branch pre body<offset before ∨ offset before+p.1.q≤branch pre body)
    (h2:again pre body grow<offset before ∨ offset before+p.1.q≤again pre body grow) :
    RuleAt (spec pre body grow tail) p.1 p.2 (offset before) := by
  have h:=PCMNativePhaseList.phase_at before p after
  refine ⟨?_,?_⟩
  · change offset before+p.1.q≤width (full pre body grow tail)
    rw [he]
    exact h.1
  · intro s a w v hs ha hw hv
    have hb:offset before+s≠branch pre body:=by omega
    have hg:offset before+s≠again pre body grow:=by omega
    have hr:=h.2 s a w v hs ha hw hv
    change (if p.2 then PCMNativePhaseList.action (before++p::after) (offset before+s) a v w
      else PCMNativePhaseList.action (before++p::after) (offset before+s) a w v)=_ at hr
    change (if p.2 then action pre body grow tail (offset before+s) a v w
      else action pre body grow tail (offset before+s) a w v)=_
    simpa [action,hb,hg,he] using hr

theorem transfer (pre body grow tail before after:List Phase) (p:Phase)
    (he:full pre body grow tail=before++p::after)
    (h1:branch pre body<offset before ∨ offset before+p.1.q≤branch pre body)
    (h2:again pre body grow<offset before ∨ offset before+p.1.q≤again pre body grow)
    (F:Word) (T h k l n y m r:Nat) (A B C D:List Nat) (out out':Word)
    (gA:Good A) (gB:Good B)
    (hr:run p.1 F (cfg T 0 h k l A B out) n=cfg T p.1.q y m r C D out') :
    ∃ t≤n,iter (step .search (some (code (spec pre body grow tail))) F)
      (cfg2 p.2 T (offset before) h k l A B out) t=
      cfg2 p.2 T (offset (before++[p])) y m r C D out' := by
  have ht:p.1.q≤(run p.1 F (cfg T 0 h k l A B out) n).state:=by rw [hr];exact Nat.le_refl _
  obtain ⟨t,ht,he'⟩:=PCMSearchPhase.until_terminal (spec pre body grow tail) p.1 p.2 (offset before)
    (phase_at pre body grow tail before after p he h1 h2) F T 0 h k l A B out gA gB n ht
  rw [hr,PCMSearchPhase.lift_cfg] at he'
  have hOffset:offset (before++[p])=offset before+p.1.q:=by rw [PCMNativePhaseList.offset_append];simp [offset]
  exact ⟨t,ht,by simpa [hOffset] using he'⟩

theorem fork_step (pre body grow tail:List Phase) (F:Word) (T h k l:Nat)
    (A B:List Nat) (out:Word) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec pre body grow tail))) F (cfg T (branch pre body) h k l A B out)=
      cfg T (if inputSymbol F h=3 then tailStart pre body grow else branch pre body+1)
        (if inputSymbol F h=3 then h else min (F.length+1) (h+1)) k l A B out := by
  have hs:branch pre body<(spec pre body grow tail).q:=by
    change branch pre body<width (full pre body grow tail)
    rw [full_width,tail_eq]
    have h:=branch_again pre body grow
    omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  by_cases ha:inputSymbol F h=3
  · simp [spec,action,ha,moveInput,moveHead,hh,appendAction]
  · simp [spec,action,ha,moveInput,moveHead,hh,appendAction]

theorem jump_step (pre body grow tail:List Phase) (F:Word) (T h k l:Nat)
    (A B:List Nat) (out:Word) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec pre body grow tail))) F (cfg T (again pre body grow) h k l A B out)=
      cfg T (offset pre) h k l A B out := by
  have hs:again pre body grow<(spec pre body grow tail).q:=by
    change again pre body grow<width (full pre body grow tail)
    rw [full_width,tail_eq];omega
  have hne:again pre body grow≠branch pre body:=Nat.ne_of_gt (branch_again pre body grow)
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  simp [spec,action,hne,moveInput,moveHead,hh,appendAction]
#print axioms branch_again
#print axioms tail_eq
#print axioms full_width
#print axioms phase_at
#print axioms transfer
#print axioms fork_step
#print axioms jump_step
end ATG.PaperII.PCMTablesCyclicLink
