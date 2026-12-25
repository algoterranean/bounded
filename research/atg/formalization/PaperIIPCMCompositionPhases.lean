import PaperIIPCMVirtualPerm
import PaperIIPCMGeneratedFinalize
import PaperIIPCMSearchPhase

/-! Native decision-phase to search-phase adapters: actual two-work
or one-work native decision phases execute on the same true input,
preserve the unused timer when appropriate, and append no bits.
Arbitrary supplied physical starting configurations, not only blank
origins, are supported. -/
namespace ATG.PaperII.PCMCompositionPhases
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter)

def silentTwin (P : PCMDecisionTwin.Spec) : Spec where
  q:=P.q
  action:=fun s a w v=>let r:=P.action s a w v;⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,0⟩
  pos:=P.pos
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,hi,h1,h2,h3,h4⟩:=P.legal s a w v hs ha hw hv
    exact ⟨hd,hi,h1,h2,h3,h4,by change 0<3;decide⟩

def silentCounter (P : PCMDecisionCounter.Spec) : Spec where
  q:=P.q
  action:=fun s a w v=>let r:=P.action s a w;⟨r.dest,r.inputMove,r.write,r.workMove,v,1,0⟩
  pos:=P.pos
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,hi,h1,h2⟩:=P.legal s a w hs ha hw
    exact ⟨hd,hi,h1,h2,hv,by change 1<3;decide,by change 0<3;decide⟩

def liftTwin (T : Nat) (out : Word) (c : Config) : Config :=
  cfg T c.state c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) out

def liftCounter (T l : Nat) (B : List Nat) (out : Word) (c : Config) : Config :=
  cfg T c.state c.inputHead (c.workHeads.getD 0 0) l (c.workCells.getD 0 []) B out

theorem liftTwin_cfg (T s h k l : Nat) (A B : List Nat) (out : Word) :
    liftTwin T out (PCMDecisionTwin.cfg T s h k l A B)=cfg T s h k l A B out:=rfl

theorem liftCounter_cfg (T s h k l : Nat) (A B : List Nat) (out : Word) :
    liftCounter T l B out (PCMDecisionCounter.cfg T s h k A)=cfg T s h k l A B out:=rfl

theorem twinStep (P : PCMDecisionTwin.Spec) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .search (some (code (silentTwin P))) F (liftTwin T out (PCMDecisionTwin.cfg T s h k l A B))=
      liftTwin T out (step .decision (some (PCMDecisionTwin.code P)) F (PCMDecisionTwin.cfg T s h k l A B)) := by
  by_cases hs:s<P.q
  · rw [liftTwin_cfg,step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hw hv,liftTwin_cfg]
    simp [silentTwin,appendAction]
  · rw [terminal_frozen (show (code (silentTwin P)).q≤(liftTwin T out (PCMDecisionTwin.cfg T s h k l A B)).state by change P.q≤s;omega),
      terminal_frozen (show (PCMDecisionTwin.code P).q≤(PCMDecisionTwin.cfg T s h k l A B).state by change P.q≤s;omega)]

theorem counterStep (P : PCMDecisionCounter.Spec) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .search (some (code (silentCounter P))) F (liftCounter T l B out (PCMDecisionCounter.cfg T s h k A))=
      liftCounter T l B out (step .decision (some (PCMDecisionCounter.code P)) F (PCMDecisionCounter.cfg T s h k A)) := by
  by_cases hs:s<P.q
  · rw [liftCounter_cfg,step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs hw,liftCounter_cfg]
    simp [silentCounter,appendAction,moveHead]
  · rw [terminal_frozen (show (code (silentCounter P)).q≤(liftCounter T l B out (PCMDecisionCounter.cfg T s h k A)).state by change P.q≤s;omega),
      terminal_frozen (show (PCMDecisionCounter.code P).q≤(PCMDecisionCounter.cfg T s h k A).state by change P.q≤s;omega)]

theorem twinRun (P : PCMDecisionTwin.Spec) (F : Word) (T s h k l n : Nat) (A B : List Nat) (out : Word)
    (gA:Good A) (gB:Good B) :
    PCMSearchPhase.run (silentTwin P) F (cfg T s h k l A B out) n=
      liftTwin T out (PCMTwinEmbed.run P F (PCMDecisionTwin.cfg T s h k l A B) n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step .search (some (code (silentTwin P))) F (PCMSearchPhase.run (silentTwin P) F (cfg T s h k l A B out) n)=
      liftTwin T out (step .decision (some (PCMDecisionTwin.code P)) F (PCMTwinEmbed.run P F (PCMDecisionTwin.cfg T s h k l A B) n))
    rw [ih]
    obtain ⟨v,x,k',l',A',B',he,gA',gB'⟩:=PCMTwinEmbed.shape P F T s h k l A B n gA gB
    rw [he]
    exact twinStep _ _ _ _ _ _ _ _ _ _ (read_good _ _ gA') (read_good _ _ gB')

def counterRun (P : PCMDecisionCounter.Spec) (F : Word) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (PCMDecisionCounter.code P)) F) c n

theorem counterShape (P : PCMDecisionCounter.Spec) (F : Word) (T s h k n : Nat) (A : List Nat) (gA:Good A) :
    ∃ v x k' A',counterRun P F (PCMDecisionCounter.cfg T s h k A) n=PCMDecisionCounter.cfg T v x k' A' ∧ Good A' := by
  induction n with
  | zero=>exact ⟨s,h,k,A,rfl,gA⟩
  | succ n ih=>
    obtain ⟨v,x,k',A',he,gA'⟩:=ih
    by_cases hl:v<P.q
    · let r:=P.action v (inputSymbol F x) (A'.getD k' 0)
      obtain ⟨hd,hi,h1,h2⟩:=P.legal _ _ _ hl (inputSymbol_bound _ _) (read_good _ _ gA')
      refine ⟨r.dest,moveInput F.length x r.inputMove,moveHead k' r.workMove,A'.set k' r.write,?_,set_good _ _ _ gA' h1⟩
      change step .decision (some (PCMDecisionCounter.code P)) F (counterRun P F (PCMDecisionCounter.cfg T s h k A) n)=_
      rw [he,PCMDecisionCounter.step_live _ _ _ _ _ _ _ hl (read_good _ _ gA')]
    · refine ⟨v,x,k',A',?_,gA'⟩
      change step .decision (some (PCMDecisionCounter.code P)) F (counterRun P F (PCMDecisionCounter.cfg T s h k A) n)=_
      rw [he]
      exact terminal_frozen (show (PCMDecisionCounter.code P).q≤(PCMDecisionCounter.cfg T v x k' A').state by change P.q≤v;omega)

theorem oneRun (P : PCMDecisionCounter.Spec) (F : Word) (T s h k l n : Nat) (A B : List Nat) (out : Word)
    (gA:Good A) (gB:Good B) :
    PCMSearchPhase.run (silentCounter P) F (cfg T s h k l A B out) n=
      liftCounter T l B out (counterRun P F (PCMDecisionCounter.cfg T s h k A) n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step .search (some (code (silentCounter P))) F (PCMSearchPhase.run (silentCounter P) F (cfg T s h k l A B out) n)=
      liftCounter T l B out (step .decision (some (PCMDecisionCounter.code P)) F (counterRun P F (PCMDecisionCounter.cfg T s h k A) n))
    rw [ih]
    obtain ⟨v,x,k',A',he,gA'⟩:=counterShape P F T s h k n A gA
    rw [he]
    exact counterStep _ _ _ _ _ _ _ _ _ _ (read_good _ _ gA') (read_good _ _ gB)

#print axioms twinRun
#print axioms oneRun
end ATG.PaperII.PCMCompositionPhases
