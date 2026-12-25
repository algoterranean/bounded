import PaperIISourcePackedResetReady
/-! Literal one-work to two-work embedding, keeping the actual completed
clock tape and its head unchanged. Applies to both packed reset and second
source interpreter. The real terminal state and physical steps are exact. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.SourcePackedTwinLift
open PaperI.Native
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)
abbrev One:=PCMDecisionCounter.Spec
abbrev Twin:=PCMDecisionTwin.Spec
def spec (P:One) : Twin where
  q:=P.q
  action s a w v:=
    let r:=P.action s a w
    ⟨r.dest,r.inputMove,r.write,r.workMove,v,1⟩
  pos:=P.pos
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,hi,h1,h2⟩:=P.legal s a w hs ha hw
    exact ⟨hd,hi,h1,h2,hv,by simp⟩
def lift (T l:Nat) (B:List Nat) (c:Config):Config:=
  PCMDecisionTwin.cfg T c.state c.inputHead (c.workHeads.getD 0 0) l (c.workCells.getD 0 []) B
theorem lift_cfg (T s x k l:Nat) (A B:List Nat):
    lift T l B (PCMDecisionCounter.cfg T s x k A)=PCMDecisionTwin.cfg T s x k l A B:=rfl
theorem live_step (P:One) (F:Word) (T s x k l:Nat) (A B:List Nat)
    (hs:s<P.q) (hA:Good A) (hB:Good B) :
    step .decision (some (PCMDecisionTwin.code (spec P))) F
      (lift T l B (PCMDecisionCounter.cfg T s x k A))=
    lift T l B (step .decision (some (PCMDecisionCounter.code P)) F
      (PCMDecisionCounter.cfg T s x k A)) := by
  rw [lift_cfg,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ hA) (read_good _ _ hB),
    PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs (read_good _ _ hA),lift_cfg]
  simp [spec,moveHead]
def run (P:One) (F:Word) (T s x k:Nat) (A:List Nat) (n:Nat):Config:=
  iter (step .decision (some (PCMDecisionCounter.code P)) F)
    (PCMDecisionCounter.cfg T s x k A) n

theorem shape (P:One) (F:Word) (T s x k:Nat) (A:List Nat) (hA:Good A) (n:Nat) :
    ∃ v y j C,run P F T s x k A n=PCMDecisionCounter.cfg T v y j C ∧ Good C := by
  induction n with
  | zero=>exact ⟨s,x,k,A,rfl,hA⟩
  | succ n ih=>
    obtain ⟨v,y,j,C,hr,hC⟩:=ih
    by_cases hs:v<P.q
    · let r:=P.action v (inputSymbol F y) (C.getD j 0)
      obtain ⟨hd,hi,hW,hM⟩:=P.legal v _ _ hs (inputSymbol_bound _ _) (read_good _ _ hC)
      refine ⟨r.dest,moveInput F.length y r.inputMove,moveHead j r.workMove,C.set j r.write,?_,set_good _ _ _ hC hW⟩
      change step .decision (some (PCMDecisionCounter.code P)) F (run P F T s x k A n)=_
      rw [hr,PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs (read_good _ _ hC)]
    · refine ⟨v,y,j,C,?_,hC⟩
      change step .decision (some (PCMDecisionCounter.code P)) F (run P F T s x k A n)=_
      rw [hr]
      exact terminal_frozen (show (PCMDecisionCounter.code P).q≤(PCMDecisionCounter.cfg T v y j C).state by exact Nat.le_of_not_gt hs)
theorem exact_run (P:One) (F:Word) (T s x k l:Nat) (A B:List Nat)
    (hA:Good A) (hB:Good B) (n:Nat) :
    iter (step .decision (some (PCMDecisionTwin.code (spec P))) F)
      (PCMDecisionTwin.cfg T s x k l A B) n=
    lift T l B (run P F T s x k A n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iter,ih]
    obtain ⟨v,y,j,C,hr,hC⟩:=shape P F T s x k A hA n
    change step .decision (some (PCMDecisionTwin.code (spec P))) F
      (lift T l B (run P F T s x k A n))=
      lift T l B (step .decision (some (PCMDecisionCounter.code P)) F (run P F T s x k A n))
    rw [hr]
    by_cases hs:v<P.q
    · exact live_step _ _ _ _ _ _ _ _ _ hs hC hB
    · rw [terminal_frozen (show (PCMDecisionCounter.code P).q≤(PCMDecisionCounter.cfg T v y j C).state by exact Nat.le_of_not_gt hs)]
      rw [lift_cfg]
      exact terminal_frozen (show (PCMDecisionTwin.code (spec P)).q≤(PCMDecisionTwin.cfg T v y j l C B).state by exact Nat.le_of_not_gt hs)

theorem terminal_in_larger (P:One) (Q:Twin) (swap:Bool) (o:Nat)
    (R:PCMReuseTwin.RuleAt Q (spec P) swap o)
    (F:Word) (T s x k l:Nat) (A B:List Nat)
    (hA:Good A) (hB:Good B) (n v y j:Nat) (C:List Nat)
    (hr:run P F T s x k A n=PCMDecisionCounter.cfg T v y j C) (ht:P.q≤v) :
    ∃ u,u≤n∧iter (step .decision (some (PCMDecisionTwin.code Q)) F)
      (PCMReuseTwin.cfg2 swap T (o+s) x k l A B) u=
      PCMReuseTwin.cfg2 swap T (o+v) y j l C B := by
  have h:=exact_run P F T s x k l A B hA hB n
  rw [hr,lift_cfg] at h
  change PCMTwinEmbed.run (spec P) F (PCMDecisionTwin.cfg T s x k l A B) n=_ at h
  have hterm:(spec P).q≤(PCMTwinEmbed.run (spec P) F (PCMDecisionTwin.cfg T s x k l A B) n).state:=by
    rw [h]; exact ht
  obtain ⟨u,hu,he⟩:=PCMReuseTwin.until_terminal Q (spec P) swap o R F T s x k l A B hA hB n hterm
  rw [h,PCMReuseTwin.lift_cfg] at he
  exact ⟨u,hu,he⟩
#print axioms lift_cfg
#print axioms live_step
#print axioms shape
#print axioms exact_run
#print axioms terminal_in_larger
end ATG.PaperII.SourcePackedTwinLift
