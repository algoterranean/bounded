import PaperIIPCMSearchPhase

/-! A single actual native search table, combining a stopped two-work
decision phase, two no-output packed sector skips, a three-movement
advance to the third sector data cell, and a genuine output drain.
Failure at the stopped source terminal emits only the true marker.
The output-related search phases use the real physical encoding/timer
orientation and do not modify the other work tape. -/
namespace ATG.PaperII.PCMSearchWrapper
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good zeroTape zero_good)
open PCMCutoff (iter iter_add)
open PCMSearchPhase (cfg2 embed RuleAt lift)
abbrev Twin:=PCMDecisionTwin.Spec

def skip1 (P : Twin) := P.q+2
def skip2 (P : Twin) := P.q+6
def advanceO (P : Twin) := P.q+10
def drainO (P : Twin) := P.q+13
def q (P : Twin) := P.q+15

def phase (M : Bool) (Q : Spec) (o s a w v : Nat) : Action :=
  if M then embed M o (Q.action s a v w) else embed M o (Q.action s a w v)

def action (P : Twin) (M : Bool) (s a w v : Nat) : Action :=
  if s<P.q then
    let r:=P.action s a w v
    ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,0⟩
  else if s=P.q then ⟨skip1 P,1,w,1,v,1,0⟩
  else if s=P.q+1 then ⟨q P,1,w,1,v,1,2⟩
  else if s<skip2 P then phase M PCMOutputSkip.spec (skip1 P) (s-skip1 P) a w v
  else if s<advanceO P then phase M PCMOutputSkip.spec (skip2 P) (s-skip2 P) a w v
  else if s<drainO P then
    if M then ⟨s+1,1,w,1,v,2,0⟩ else ⟨s+1,1,w,2,v,1,0⟩
  else phase M PCMOutputDrain.spec (drainO P) (s-drainO P) a w v

def LegalAction (q : Nat) (r : Action) : Prop :=
  r.dest≤q+1 ∧ r.inputMove<3 ∧ r.write<3 ∧ r.workMove<3 ∧ r.write2<3 ∧ r.workMove2<3 ∧ r.out<3

theorem phase_legal (M : Bool) (Q : Spec) (o q s a w v : Nat)
    (hO:o+Q.q≤q) (hs:s<Q.q) (ha:a<4) (hw:w<3) (hv:v<3) :
    LegalAction q (phase M Q o s a w v) := by
  cases M with
  | false =>
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=Q.legal s a w v hs ha hw hv
    simp [phase,embed,LegalAction,hi,h1,h2,h3,h4,ho];omega
  | true =>
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=Q.legal s a v w hs ha hv hw
    simp [phase,embed,LegalAction,hi,h1,h2,h3,h4,ho];omega

def spec (P : Twin) (M : Bool) : Spec where
  q:=q P
  action:=action P M
  pos:=by unfold q;omega
  legal:=by
    intro s a w v hs ha hw hv
    change LegalAction (q P) (action P M s a w v)
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=P.legal s a w v h ha hw hv
      simp [LegalAction,q,hi,h1,h2,h3,h4];omega
    · split
      · simp [LegalAction,q,skip1,hw,hv]
      · split
        · simp [LegalAction,hw,hv]
        · split
          · rename_i h1 h2 h3 h4
            exact phase_legal _ _ _ _ _ _ _ _ (by change skip1 P+4≤q P;unfold skip1 q;omega)
              (by change s-skip1 P<4;unfold skip1 skip2 at *;omega) ha hw hv
          · split
            · rename_i h1 h2 h3 h4 h5
              exact phase_legal _ _ _ _ _ _ _ _ (by change skip2 P+4≤q P;unfold skip2 q;omega)
                (by change s-skip2 P<4;unfold skip2 advanceO at *;omega) ha hw hv
            · split
              · split <;> simp [LegalAction,hw,hv,q] <;> unfold drainO at * <;> omega
              · exact phase_legal _ _ _ _ _ _ _ _ (by change drainO P+2≤q P;unfold drainO q;omega)
                  (by change s-drainO P<2;unfold drainO q at *;omega) ha hw hv

theorem skip1_at (P : Twin) (M : Bool) :
    RuleAt (spec P M) PCMOutputSkip.spec M (skip1 P) := by
  refine ⟨by change skip1 P+4≤q P;unfold skip1 q;omega,?_⟩
  intro s a w v hs ha hw hv
  change s<4 at hs
  have h1:¬skip1 P+s<P.q:=by unfold skip1;omega
  have h0:skip1 P+s≠P.q:=by unfold skip1;omega
  have h2:skip1 P+s≠P.q+1:=by unfold skip1;omega
  have h3:skip1 P+s<skip2 P:=by unfold skip1 skip2;omega
  have h4:skip1 P+s-skip1 P=s:=by omega
  cases M <;> simp [spec,action,phase,h1,h0,h2,h3,h4]

theorem skip2_at (P : Twin) (M : Bool) :
    RuleAt (spec P M) PCMOutputSkip.spec M (skip2 P) := by
  refine ⟨by change skip2 P+4≤q P;unfold skip2 q;omega,?_⟩
  intro s a w v hs ha hw hv
  change s<4 at hs
  have h1:¬skip2 P+s<P.q:=by unfold skip2;omega
  have h0:skip2 P+s≠P.q:=by unfold skip2;omega
  have h2:skip2 P+s≠P.q+1:=by unfold skip2;omega
  have h3:¬skip2 P+s<skip2 P:=by omega
  have h4:skip2 P+s<advanceO P:=by unfold skip2 advanceO;omega
  have h5:skip2 P+s-skip2 P=s:=by omega
  cases M <;> simp [spec,action,phase,h1,h0,h2,h3,h4,h5]

theorem drain_at (P : Twin) (M : Bool) :
    RuleAt (spec P M) PCMOutputDrain.spec M (drainO P) := by
  refine ⟨by change drainO P+2≤q P;unfold drainO q;omega,?_⟩
  intro s a w v hs ha hw hv
  change s<2 at hs
  have h1:¬drainO P+s<P.q:=by unfold drainO;omega
  have h0:drainO P+s≠P.q:=by unfold drainO;omega
  have h2:drainO P+s≠P.q+1:=by unfold drainO;omega
  have h3:¬drainO P+s<skip2 P:=by unfold drainO skip2;omega
  have h4:¬drainO P+s<advanceO P:=by unfold drainO advanceO;omega
  have h5:¬drainO P+s<drainO P:=by omega
  have h6:drainO P+s-drainO P=s:=by omega
  cases M <;> simp [spec,action,phase,h1,h0,h2,h3,h4,h5,h6]

def decisionLift (T : Nat) (c : Config) : Config :=
  cfg T c.state c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) []

theorem decisionLift_cfg (T s h k l : Nat) (A B : List Nat) :
    decisionLift T (PCMDecisionTwin.cfg T s h k l A B)=cfg T s h k l A B [] := rfl

theorem decisionLift_step (P : Twin) (M : Bool) (F : Word) (T s h k l : Nat) (A B : List Nat)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .search (some (code (spec P M))) F (decisionLift T (PCMDecisionTwin.cfg T s h k l A B))=
      decisionLift T (step .decision (some (PCMDecisionTwin.code P)) F (PCMDecisionTwin.cfg T s h k l A B)) := by
  rw [decisionLift_cfg,step_live _ _ _ _ _ _ _ _ _ _ (by change s<q P;unfold q;omega) hw hv,
    PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hw hv,decisionLift_cfg]
  simp [spec,action,hs,appendAction]

def srun (P : Twin) (M : Bool) (F : Word) (T t : Nat) : Config :=
  iter (step .search (some (code (spec P M))) F) (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) t

def drun (P : Twin) (F : Word) (T t : Nat) : Config :=
  PCMQuadConjunction.drun P F T t

theorem decisionMirror (P : Twin) (M : Bool) (F : Word) (T t : Nat)
    (pre:∀ j<t,(drun P F T j).state<P.q) :
    srun P M F T t=decisionLift T (drun P F T t) := by
  induction t with
  | zero=>rfl
  | succ n ih=>
    have hi:=ih (fun j hj=>pre j (by omega))
    obtain ⟨s,h,k,l,A,B,he,hs,hh,hA,hB⟩:=PCMQuadConjunction.shape_bound P F T n
    change drun P F T n=_ at he
    have hl:=pre n (by omega)
    rw [he] at hl
    change s<P.q at hl
    change step .search (some (code (spec P M))) F (srun P M F T n)=
      decisionLift T (step .decision (some (PCMDecisionTwin.code P)) F (drun P F T n))
    rw [hi,he]
    exact decisionLift_step _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA) (read_good _ _ hB)

theorem decisionUntil (P : Twin) (M : Bool) (F : Word) (T t : Nat)
    (term:P.q≤(drun P F T t).state) :
    ∃ n,n≤t ∧ srun P M F T n=decisionLift T (drun P F T t) := by
  let E:=fun j=>P.q≤(drun P F T j).state
  have hE:∃ j,E j:=⟨t,term⟩
  let j:=Nat.find hE
  have hj:j≤t:=Nat.find_min' hE term
  have hJ:E j:=Nat.find_spec hE
  have pre:∀ i<j,(drun P F T i).state<P.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn;omega
  have he:drun P F T t=drun P F T j:=by
    unfold drun PCMQuadConjunction.drun PCMTwinEmbed.run
    rw [show t=j+(t-j) by omega,iter_add]
    change iter (step .decision (some (PCMDecisionTwin.code P)) F) (drun P F T j) (t-j)=_
    generalize t-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hJ
  exact ⟨j,hj,(decisionMirror P M F T j pre).trans (congrArg (decisionLift T) he.symm)⟩

theorem lift_orientation (M : Bool) (T s h k l : Nat) (A B : List Nat) :
    decisionLift T (PCMReuseTwin.cfg2 M T s h k l A B)=cfg2 M T s h k l A B [] := by
  cases M <;> rfl

theorem enter (P : Twin) (M : Bool) (F : Word) (T h k l : Nat) (A B : List Nat)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec P M))) F (cfg2 M T P.q h k l A B [])=
      cfg2 M T (skip1 P) h k l A B [] := by
  have hs:P.q<(spec P M).q:=by change P.q<q P;unfold q;omega
  cases M with
  | false =>
    simp only [cfg2,Bool.false_eq_true,if_false]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
    simp [spec,action,moveInput,moveHead,hh,appendAction]
  | true =>
    simp only [cfg2,if_true]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gB) (read_good _ _ gA)]
    simp [spec,action,moveInput,moveHead,hh,appendAction]

theorem fail (P : Twin) (M : Bool) (F : Word) (T h k l : Nat) (A B : List Nat)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec P M))) F (cfg2 M T (P.q+1) h k l A B [])=
      cfg2 M T (q P) h k l A B (mark []) := by
  have hs:P.q+1<(spec P M).q:=by change P.q+1<q P;unfold q;omega
  cases M with
  | false =>
    simp only [cfg2,Bool.false_eq_true,if_false]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
    simp [spec,action,show ¬P.q+1<P.q by omega,moveInput,moveHead,hh,appendAction,mark]
  | true =>
    simp only [cfg2,if_true]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gB) (read_good _ _ gA)]
    simp [spec,action,show ¬P.q+1<P.q by omega,moveInput,moveHead,hh,appendAction,mark]

theorem advanceTick (P : Twin) (M : Bool) (F : Word) (T s h k l : Nat) (A B : List Nat)
    (hs:advanceO P≤s) (hs':s<drainO P) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec P M))) F (cfg2 M T s h k l A B [])=
      cfg2 M T (s+1) h (k+1) l A B [] := by
  have hq:s<(spec P M).q:=by change s<q P;unfold drainO at hs';unfold q;omega
  have h1:¬s<P.q:=by unfold advanceO at hs;omega
  have h0:s≠P.q:=by unfold advanceO at hs;omega
  have h2:s≠P.q+1:=by unfold advanceO at hs;omega
  have h3:¬s<skip2 P:=by unfold advanceO at hs;unfold skip2;omega
  have h4:¬s<advanceO P:=by omega
  cases M with
  | false =>
    simp only [cfg2,Bool.false_eq_true,if_false]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)]
    simp [spec,action,h1,h0,h2,h3,h4,hs',moveInput,moveHead,hh,appendAction]
  | true =>
    simp only [cfg2,if_true]
    rw [step_live _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gB) (read_good _ _ gA)]
    simp [spec,action,h1,h0,h2,h3,h4,hs',moveInput,moveHead,hh,appendAction]

theorem advance (P : Twin) (M : Bool) (F : Word) (T h k l j : Nat) (A B : List Nat)
    (hj:j≤3) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    iter (step .search (some (code (spec P M))) F) (cfg2 M T (advanceO P) h k l A B []) j=
      cfg2 M T (advanceO P+j) h (k+j) l A B [] := by
  induction j with
  | zero=>simp [iter]
  | succ n ih=>
    rw [iter,ih (by omega),advanceTick _ _ _ _ _ _ _ _ _ _ (by omega)
      (by unfold advanceO drainO;omega) hh gA gB]
    simp [Nat.add_assoc]

#print axioms skip1_at
#print axioms skip2_at
#print axioms drain_at
#print axioms decisionUntil
#print axioms enter
#print axioms fail
#print axioms advance
end ATG.PaperII.PCMSearchWrapper
