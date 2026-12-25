import PaperIISourcePackedFinalCfg
import PaperIIPCMSearchPhase
/-! Exact adapter to the independently verified generic search-phase
link theorem, and an actual five-phase serial source table. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceSerialPhase
open PaperI.Native ATG.PaperII.SourceModel ATG.PaperII.FairProducer
open ATG.PaperII.SourcePackedTotal ATG.PaperII.SourcePackedReset
open ATG.PaperII.SourcePackedRewindInput
abbrev Bits := PaperI.Native.Bits

def adaptAct (r : SourceSearchTwin.Action) : PCMSearchTwin.Action :=
  ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,r.out⟩
def adapt (P : SourceSearchTwin.Spec) : PCMSearchTwin.Spec where
  q:=P.q
  action:=fun s a w v=>adaptAct (P.action s a w v)
  pos:=P.pos
  legal:=P.legal

theorem adapt_code (P : SourceSearchTwin.Spec) :
    PCMSearchTwin.code (adapt P)=SourceSearchTwin.code P := rfl

theorem iter_eq (f:Config→Config) (c:Config) (n:Nat) :
    PCMCutoff.iter f c n=iterate f c n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [PCMCutoff.iter,iterate,ih]

def A (P:Routine) := adapt (SourcePackedMachine.spec (source P))
def B := adapt (resetSpec false)
def C := adapt (resetSpec true)
def D := adapt rewindSpec

def offB (P:Routine) := (A P).q
def offC (P:Routine) := offB P+B.q
def offD (P:Routine) := offC P+C.q
def offE (P:Routine) := offD P+D.q
def q (P Q:Routine) := offE P+(A Q).q

def action (P Q:Routine) (s a w v:Nat) : PCMSearchTwin.Action :=
  if s<offB P then (A P).action s a w v
  else if s<offC P then PCMSearchPhase.embed false (offB P) (B.action (s-offB P) a w v)
  else if s<offD P then PCMSearchPhase.embed false (offC P) (C.action (s-offC P) a w v)
  else if s<offE P then PCMSearchPhase.embed false (offD P) (D.action (s-offD P) a w v)
  else PCMSearchPhase.embed false (offE P) ((A Q).action (s-offE P) a w v)

theorem action_legal (P Q:Routine) (s a w v:Nat) (hs:s<q P Q) (ha:a<4) (hw:w<3) (hv:v<3) :
    let r:=action P Q s a w v
    r.dest≤q P Q+1 ∧ r.inputMove<3 ∧ r.write<3 ∧ r.workMove<3 ∧
      r.write2<3 ∧ r.workMove2<3 ∧ r.out<3 := by
  have hAB:offB P≤q P Q:=by unfold q offE offD offC;omega
  have hBC:offC P≤q P Q:=by unfold q offE offD;omega
  have hCD:offD P≤q P Q:=by unfold q offE;omega
  have hDE:offE P≤q P Q:=by unfold q;omega
  unfold action
  split
  · rename_i h
    obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩:=(A P).legal s a w v h ha hw hv
    exact ⟨by change _≤q P Q+1;change _≤offB P+1 at hd;omega,h1,h2,h3,h4,h5,h6⟩
  · split
    · rename_i h0 h
      have hs':s-offB P<B.q:=by unfold offC at h;omega
      obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩:=B.legal _ a w v hs' ha hw hv
      refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
      change offB P+(B.action _ _ _ _).dest≤q P Q+1
      unfold offC at hBC
      omega
    · split
      · rename_i h0 h1 h
        have hs':s-offC P<C.q:=by unfold offD at h;omega
        obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩:=C.legal _ a w v hs' ha hw hv
        refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
        change offC P+(C.action _ _ _ _).dest≤q P Q+1
        unfold offD at hCD
        omega
      · split
        · rename_i h0 h1 h2 h
          have hs':s-offD P<D.q:=by unfold offE at h;omega
          obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩:=D.legal _ a w v hs' ha hw hv
          refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
          change offD P+(D.action _ _ _ _).dest≤q P Q+1
          unfold offE at hDE
          omega
        · have hs':s-offE P<(A Q).q:=by unfold q at hs;omega
          obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩:=(A Q).legal _ a w v hs' ha hw hv
          refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
          change offE P+((A Q).action _ _ _ _).dest≤q P Q+1
          unfold q
          omega

def serial (P Q:Routine) : PCMSearchTwin.Spec where
  q:=q P Q
  action:=action P Q
  pos:=by unfold q offE offD offC offB; have:=(A P).pos;omega
  legal:=action_legal P Q

theorem ruleA (P Q:Routine) : PCMSearchPhase.RuleAt (serial P Q) (A P) false 0 := by
  refine ⟨by change 0+(A P).q≤q P Q;unfold q offE offD offC offB;omega,?_⟩
  intro s a w v hs ha hw hv
  simp [serial,action,offB,hs,PCMSearchPhase.embed]

theorem ruleB (P Q:Routine) : PCMSearchPhase.RuleAt (serial P Q) B false (offB P) := by
  refine ⟨by change offC P≤q P Q;unfold q offE offD;omega,?_⟩
  intro s a w v hs ha hw hv
  have h1:¬offB P+s<offB P:=by omega
  have h2:offB P+s<offC P:=by unfold offC;omega
  simp [serial,action,h1,h2]

theorem ruleC (P Q:Routine) : PCMSearchPhase.RuleAt (serial P Q) C false (offC P) := by
  refine ⟨by change offD P≤q P Q;unfold q offE;omega,?_⟩
  intro s a w v hs ha hw hv
  have h1:¬offC P+s<offB P:=by unfold offC;omega
  have h2:¬offC P+s<offC P:=by omega
  have h3:offC P+s<offD P:=by unfold offD;omega
  simp [serial,action,h1,h2,h3]

theorem ruleD (P Q:Routine) : PCMSearchPhase.RuleAt (serial P Q) D false (offD P) := by
  refine ⟨by change offE P≤q P Q;unfold q;omega,?_⟩
  intro s a w v hs ha hw hv
  have h1:¬offD P+s<offB P:=by unfold offD offC;omega
  have h2:¬offD P+s<offC P:=by unfold offD;omega
  have h3:¬offD P+s<offD P:=by omega
  have h4:offD P+s<offE P:=by unfold offE;omega
  simp [serial,action,h1,h2,h3,h4]

theorem ruleE (P Q:Routine) : PCMSearchPhase.RuleAt (serial P Q) (A Q) false (offE P) := by
  refine ⟨by change offE P+(A Q).q≤q P Q;exact Nat.le_refl _,?_⟩
  intro s a w v hs ha hw hv
  have h1:¬offE P+s<offB P:=by unfold offE offD offC;omega
  have h2:¬offE P+s<offC P:=by unfold offE offD;omega
  have h3:¬offE P+s<offD P:=by unfold offE;omega
  have h4:¬offE P+s<offE P:=by omega
  simp [serial,action,h1,h2,h3,h4]

/-- Generic phase link in the exact FairProducer iteration naming
used by the literal native source hull. -/
theorem phase_link (P Q:PCMSearchTwin.Spec) (o:Nat) (R:PCMSearchPhase.RuleAt P Q false o)
    (x:Bits) (T s i h k:Nat) (X Y:List Nat) (w:Bits)
    (hX:PCMClockSplice.Good X) (hY:PCMClockSplice.Good Y)
    (n d j h' k':Nat) (X' Y':List Nat) (w':Bits)
    (he:iterate (step .search (some (PCMSearchTwin.code Q)) x)
      (SourceSearchTwin.cfg s i h k X Y w) n=SourceSearchTwin.cfg d j h' k' X' Y' w')
    (ht:Q.q≤d) :
    ∃ t≤n,iterate (step .search (some (PCMSearchTwin.code P)) x)
      (SourceSearchTwin.cfg (o+s) i h k X Y w) t=
        SourceSearchTwin.cfg (o+d) j h' k' X' Y' w' := by
  have hc:Q.q≤(PCMSearchPhase.run Q x (PCMSearchTwin.cfg T s i h k X Y w) n).state:=by
    unfold PCMSearchPhase.run
    rw [iter_eq]
    exact he ▸ ht
  obtain ⟨t,htn,hr⟩:=PCMSearchPhase.until_terminal P Q false o R x T s i h k X Y w hX hY n hc
  unfold PCMSearchPhase.run at hr
  rw [iter_eq,iter_eq] at hr
  change iterate (step .search (some (PCMSearchTwin.code Q)) x) (PCMSearchTwin.cfg T s i h k X Y w) n=PCMSearchTwin.cfg T d j h' k' X' Y' w' at he
  rw [he] at hr
  exact ⟨t,htn,hr⟩

#print axioms adapt_code
#print axioms iter_eq
#print axioms action_legal
#print axioms ruleA
#print axioms ruleB
#print axioms ruleC
#print axioms ruleD
#print axioms ruleE
#print axioms phase_link
end ATG.PaperII.SourceSerialPhase
