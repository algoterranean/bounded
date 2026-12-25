import PaperIIPCMTwinEmbed

/-! Restore encoded source head to physical origin after initialization.
Actual backward sector traversal on first physical tape, exact unary
timer on second physical tape untouched. -/
namespace ATG.PaperII.PCMRewindTwin
open PaperI.Native PCMDecisionTwin
open PCMLinkPasses (backAction)
open PCMClockSplice (Good read_good set_good)
open PCMFiveSector (Packed offset)
open PCMRight (tape)
open PCMCutoff (iter iter_add)

def oneAction (s _a z : Nat) : PCMDecisionCounter.Action :=
  if s<20 then backAction s z else ⟨21,1,z,1⟩

def oneSpec : PCMDecisionCounter.Spec where
  q:=21
  action:=oneAction
  pos:=by decide
  legal:=by
    intro s a z hs ha hz
    unfold oneAction
    split
    · rename_i h
      obtain ⟨h1,h2,h3,h4⟩:=PCMSourceSimulator.back_legal s z h hz
      exact ⟨by omega,h2,h3,h4⟩
    · simp [hz]

def spec : PCMDecisionTwin.Spec where
  q:=21
  action s a w v :=
    let r:=oneAction s a w
    ⟨r.dest,r.inputMove,r.write,r.workMove,v,1⟩
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,hi,hW,hM⟩:=oneSpec.legal s a w hs ha hw
    exact ⟨hd,hi,hW,hM,hv,by simp⟩

theorem back_pass : PCMLinkPasses.BackPass oneSpec 0 := by
  refine ⟨by decide,?_⟩
  intro s a z hs ha hz
  simp [oneSpec,oneAction,hs,PCMVirtualSector.shifted]

def lift (T L : Nat) (c : Config) : Config :=
  cfg T c.state c.inputHead (c.workHeads.getD 0 0) 1 (c.workCells.getD 0 []) (tape T L)

theorem lift_cfg (T L s x k : Nat) (A : List Nat) :
    lift T L (PCMDecisionCounter.cfg T s x k A)=cfg T s x k 1 A (tape T L) := rfl

theorem local_step (F : ATG.PaperII.Word) (T L s x k : Nat) (A : List Nat) (hA:Good A) :
    step .decision (some (code spec)) F (lift T L (PCMDecisionCounter.cfg T s x k A))=
      lift T L (step .decision (some (PCMDecisionCounter.code oneSpec)) F (PCMDecisionCounter.cfg T s x k A)) := by
  by_cases hs:s<21
  · rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ hA) (read_good _ _ (PCMClockSplice.tape_good T L)),
      PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs (read_good _ _ hA),lift_cfg]
    simp [spec,oneSpec,moveHead]
  · rw [terminal_frozen (show (code spec).q≤(lift T L (PCMDecisionCounter.cfg T s x k A)).state by
      change 21≤s;omega),terminal_frozen (show (PCMDecisionCounter.code oneSpec).q≤(PCMDecisionCounter.cfg T s x k A).state by change 21≤s;omega)]

def oneRun (F : ATG.PaperII.Word) (T s x k : Nat) (A : List Nat) (n : Nat) : Config :=
  iter (step .decision (some (PCMDecisionCounter.code oneSpec)) F) (PCMDecisionCounter.cfg T s x k A) n

theorem shape (F : ATG.PaperII.Word) (T s x k : Nat) (A : List Nat) (n : Nat) (hA:Good A) :
    ∃ v y l B,oneRun F T s x k A n=PCMDecisionCounter.cfg T v y l B ∧ Good B := by
  induction n with
  | zero=>exact ⟨s,x,k,A,rfl,hA⟩
  | succ n ih =>
    obtain ⟨v,y,l,B,he,hB⟩:=ih
    by_cases hl:v<21
    · let r:=oneAction v (inputSymbol F y) (B.getD l 0)
      obtain ⟨hd,hi,hw,hm⟩:=oneSpec.legal v (inputSymbol F y) (B.getD l 0) hl (inputSymbol_bound _ _) (read_good _ _ hB)
      refine ⟨r.dest,moveInput F.length y r.inputMove,moveHead l r.workMove,B.set l r.write,?_,set_good _ _ _ hB hw⟩
      change step .decision (some (PCMDecisionCounter.code oneSpec)) F (oneRun F T s x k A n)=_
      rw [he,PCMDecisionCounter.step_live _ _ _ _ _ _ _ hl (read_good _ _ hB)]
      rfl
    · refine ⟨v,y,l,B,?_,hB⟩
      change step .decision (some (PCMDecisionCounter.code oneSpec)) F (oneRun F T s x k A n)=_
      rw [he]
      exact terminal_frozen (show (PCMDecisionCounter.code oneSpec).q≤(PCMDecisionCounter.cfg T v y l B).state by change 21≤v;omega)

theorem mirror (F : ATG.PaperII.Word) (T L s x k : Nat) (A : List Nat) (n : Nat) (hA:Good A) :
    iter (step .decision (some (code spec)) F) (cfg T s x k 1 A (tape T L)) n=
      lift T L (oneRun F T s x k A n) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [iter,ih]
    obtain ⟨v,y,l,B,he,hB⟩:=shape F T s x k A n hA
    change step .decision (some (code spec)) F (lift T L (oneRun F T s x k A n))=
      lift T L (step .decision (some (PCMDecisionCounter.code oneSpec)) F (oneRun F T s x k A n))
    rw [he]
    exact local_step _ _ _ _ _ _ _ hB

theorem rewind_all (F : ATG.PaperII.Word) (T b L : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) :
    iter (step .decision (some (code spec)) F) (cfg T 0 0 (offset b L 5) 1 A (tape T L)) (10*L+31)=
      cfg T spec.q 0 b 1 A (tape T L) := by
  have hA:Good A:=(pack 0 (by decide)).good
  rw [mirror _ _ _ _ _ _ _ _ hA]
  have hb:=PCMLinkPasses.backAll oneSpec 0 back_pass F T 0 b L 5 A H D pack (by decide) (by omega)
  have hb' : oneRun F T 0 0 (offset b L 5) A (10*L+30)=PCMDecisionCounter.cfg T 20 0 b A := by
    simpa [oneRun,offset,show 5*(2*L+6)=10*L+30 by omega] using hb
  have hn:oneRun F T 0 0 (offset b L 5) A (10*L+31)=PCMDecisionCounter.cfg T 21 0 b A := by
    rw [show 10*L+31=(10*L+30)+1 by omega]
    unfold oneRun
    rw [iter]
    change step .decision (some (PCMDecisionCounter.code oneSpec)) F (oneRun F T 0 0 (offset b L 5) A (10*L+30))=_
    rw [hb',PCMDecisionCounter.step_live _ _ _ _ _ _ _ (by decide) (read_good _ _ hA)]
    simp [oneSpec,oneAction,moveInput,moveHead]
  rw [hn,lift_cfg]
  rfl

#print axioms rewind_all
end ATG.PaperII.PCMRewindTwin
