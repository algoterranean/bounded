import PaperIISourceRecursionCyclicSpec
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.SourceRecursionCyclic
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good)
open PCMNativePhaseList (Phase offset)
open PCMSearchPhase (RuleAt run cfg2)
open PCMCompositionPhases (silentCounter)
open PCMCutoff (iter iter_add)
open SourceRecursionPhysical (Ready)
abbrev Search := SourceRecursionShift.Search

/-- Exact native branch, both orientations. Real external marked input
symbol 2 denotes the next unary iteration; no external choice of branch. -/
theorem fork_step (P:Search) (pre p0 p1:List Phase) (M:Bool) (F:Word) (T h k l:Nat)
    (A B:List Nat) (out:Word) (hh:h≤F.length+1) (gA:Good A) (gB:Good B):
    step .search (some (code (machine P pre p0 p1))) F
      (cfg T (forkAt P pre M) h k l A B out)=
    cfg T (if inputSymbol F h=2 then bodyAt P pre M else tailAt P pre p0 M) h k l A B out := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=ordered P pre p0 p1
  have hs:forkAt P pre M<(machine P pre p0 p1).q:=by
    change forkAt P pre M<PCMNativePhaseList.width (full P pre p0 p1)
    cases M <;> omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  have hne:forkAt P pre true≠forkAt P pre false:=by omega
  cases M <;> simp [machine,action,hne,moveInput,moveHead,hh,appendAction]

/-- Actual completed iteration commits precisely one external input move
and changes the orientation, using a true backward jump on the odd phase. -/
theorem jump_step (P:Search) (pre p0 p1:List Phase) (M:Bool) (F:Word) (T h k l:Nat)
    (A B:List Nat) (out:Word) (hh:h≤F.length) (gA:Good A) (gB:Good B):
    step .search (some (code (machine P pre p0 p1))) F
      (cfg T (jumpAt P pre M) h k l A B out)=
    cfg T (forkAt P pre (!M)) (h+1) k l A B out := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=ordered P pre p0 p1
  have hs:jumpAt P pre M<(machine P pre p0 p1).q:=by
    change jumpAt P pre M<PCMNativePhaseList.width (full P pre p0 p1)
    cases M <;> omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  have h01:jumpAt P pre false≠forkAt P pre false:=by omega
  have h02:jumpAt P pre false≠forkAt P pre true:=by omega
  have h11:jumpAt P pre true≠forkAt P pre false:=by omega
  have h12':jumpAt P pre true≠forkAt P pre true:=by omega
  have h21:jumpAt P pre true≠jumpAt P pre false:=by omega
  cases M <;> simp [machine,action,h01,h02,h11,h12',h21,moveInput,moveHead,appendAction,
    show h+2-1=h+1 by omega,show h+1≤F.length+1 by omega]

theorem exit_step (P:Search) (pre p0 p1:List Phase) (M:Bool) (F:Word) (T h k l:Nat)
    (A B:List Nat) (out:Word) (hh:h≤F.length+1) (gA:Good A) (gB:Good B):
    step .search (some (code (machine P pre p0 p1))) F
      (cfg T (exitAt P pre p0 p1 M) h k l A B out)=
    cfg T (machine P pre p0 p1).q h k l A B out := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=ordered P pre p0 p1
  have hs:exitAt P pre p0 p1 M<(machine P pre p0 p1).q:=by
    change exitAt P pre p0 p1 M<PCMNativePhaseList.width (full P pre p0 p1)
    cases M <;> omega
  have hE1:exitAt P pre p0 p1 M≠forkAt P pre false:=by cases M <;> omega
  have hE2:exitAt P pre p0 p1 M≠forkAt P pre true:=by cases M <;> omega
  have hE3:exitAt P pre p0 p1 M≠jumpAt P pre false:=by cases M <;> omega
  have hE4:exitAt P pre p0 p1 M≠jumpAt P pre true:=by cases M <;> omega
  have hE5:exitAt P pre p0 p1 M=exitAt P pre p0 p1 false ∨
    exitAt P pre p0 p1 M=exitAt P pre p0 p1 true:=by cases M <;> simp
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  simp [machine,action,hE1,hE2,hE3,hE4,hE5,moveInput,moveHead,hh,appendAction]

def bodyBefore (P:Search) (pre:List Phase) (M:Bool):List Phase := before P pre M++[fork]
def remaining (P:Search) (M:Bool):List Phase := if M then [] else segment P true
def suffix (p0 p1:List Phase):List Phase := p0++[fork]++p1++[fork]

theorem body_rule (P:Search) (pre p0 p1:List Phase) (M:Bool):
    RuleAt (machine P pre p0 p1) (body P M).1 false (bodyAt P pre M) := by
  have hBefore:offset (bodyBefore P pre M)=bodyAt P pre M:=by
    simp [bodyBefore,bodyAt,forkAt,PCMNativePhaseList.offset_append,offset,
      PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop]
  have hLayout:full P pre p0 p1=bodyBefore P pre M++body P M::([reset M,fork]++remaining P M++suffix p0 p1):=by
    cases M <;> simp [full,loopPrefix,bodyBefore,before,remaining,suffix,segment,List.append_assoc]
  have ho:ordinary P pre p0 p1 (bodyAt P pre M) (body P M).1.q:=by
    intro j hj
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=ordered P pre p0 p1
    have hh:bodyAt P pre M+(body P M).1.q=resetAt P pre M:=rfl
    cases M <;> omega
  rw [←hBefore] at ho ⊢
  exact phase_at P pre p0 p1 _ _ (body P M) hLayout ho

def resetBefore (P:Search) (pre:List Phase) (M:Bool):List Phase := bodyBefore P pre M++[body P M]

theorem reset_rule (P:Search) (pre p0 p1:List Phase) (M:Bool):
    RuleAt (machine P pre p0 p1) (reset M).1 false (resetAt P pre M) := by
  have hBefore:offset (resetBefore P pre M)=resetAt P pre M:=by
    simp [resetBefore,bodyBefore,resetAt,bodyAt,forkAt,PCMNativePhaseList.offset_append,offset,
      PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop]
    omega
  have hLayout:full P pre p0 p1=resetBefore P pre M++reset M::([fork]++remaining P M++suffix p0 p1):=by
    cases M <;> simp [full,loopPrefix,bodyBefore,resetBefore,before,remaining,suffix,segment,List.append_assoc]
  have ho:ordinary P pre p0 p1 (resetAt P pre M) (reset M).1.q:=by
    intro j hj
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=ordered P pre p0 p1
    have hh:resetAt P pre M+(reset M).1.q=jumpAt P pre M:=rfl
    cases M <;> omega
  rw [←hBefore] at ho ⊢
  exact phase_at P pre p0 p1 _ _ (reset M) hLayout ho

/-- A true decision phase may be embedded without touching the second
physical work tape or the append-only output. All source rows are actual. -/
theorem counter_transfer (Q:PCMDecisionCounter.Spec) (whole:Spec) (off:Nat)
    (R:RuleAt whole (silentCounter Q) false off)
    (G:Word) (T h k l n y m:Nat) (A B C:List Nat) (out:Word)
    (gA:Good A) (gB:Good B)
    (hr:iter (step .decision (some (PCMDecisionCounter.code Q)) G) (PCMDecisionCounter.cfg T 0 h k A) n=
      PCMDecisionCounter.cfg T Q.q y m C):
    ∃ u≤n,iter (step .search (some (code whole)) G) (cfg T off h k l A B out) u=
      cfg T (off+Q.q) y m l C B out := by
  have hx:=PCMCompositionPhases.oneRun Q G T 0 h k l n A B out gA gB
  change run (silentCounter Q) G (cfg T 0 h k l A B out) n=
    PCMCompositionPhases.liftCounter T l B out (iter (step .decision (some (PCMDecisionCounter.code Q)) G) (PCMDecisionCounter.cfg T 0 h k A) n) at hx
  rw [hr,PCMCompositionPhases.liftCounter_cfg] at hx
  have ht:(silentCounter Q).q≤(run (silentCounter Q) G (cfg T 0 h k l A B out) n).state:=by
    rw [hx];exact Nat.le_refl _
  obtain ⟨u,hu,he⟩:=PCMSearchPhase.until_terminal whole (silentCounter Q) false off R G T 0 h k l A B out gA gB n ht
  rw [hx,PCMSearchPhase.lift_cfg] at he
  exact ⟨u,hu,he⟩

end ATG.PaperII.SourceRecursionCyclic
#print axioms ATG.PaperII.SourceRecursionCyclic.fork_step
#print axioms ATG.PaperII.SourceRecursionCyclic.jump_step
#print axioms ATG.PaperII.SourceRecursionCyclic.exit_step
#print axioms ATG.PaperII.SourceRecursionCyclic.body_rule
#print axioms ATG.PaperII.SourceRecursionCyclic.reset_rule
#print axioms ATG.PaperII.SourceRecursionCyclic.counter_transfer
