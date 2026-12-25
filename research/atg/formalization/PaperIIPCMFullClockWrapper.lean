import PaperIIPCMRewindTwin

/-! One actual full decision table linking physical clock generation,
packed initialization, rewind, and exact stopped source simulation.
Three genuine physical work tapes used, two blank. -/
namespace ATG.PaperII.PCMFullClockWrapper
open PaperI.Native PCMDecisionFull PCMEnum PCMClocked PCMKernelClosure
open PCMTwinEmbed (Layout embed cfg3 lift RuleAt)
open PCMClockSplice (Good zeroTape zero_good tape_good)
open PCMRight (tape)
open PCMFiveSector (offset)
open PCMCutoff (iter iter_add iter_chain)
abbrev Source := PCMDecisionFull.Spec

def initO (d : Nat) := (PCMPolynomialClock.spec d).q
def backO (d : Nat) := initO d+PCMInitPacked.spec.q
def simO (d : Nat) := backO d+PCMRewindTwin.spec.q
def q (P : Source) (d : Nat) := simO d+(PCMTimedSimulator.spec P).q
def layout (d : Nat) : Layout := if d%2=0 then .second else .third

def phase (M : Layout) (Q : PCMDecisionTwin.Spec) (o s a w v x y z : Nat) : Action :=
  match M with
  | .first=>embed M o (Q.action s a w v) x y z
  | .second=>embed M o (Q.action s a x w) v y z
  | .third=>embed M o (Q.action s a x v) w y z

def action (P : Source) (d s a w v x y z : Nat) : Action :=
  if s < initO d then phase .first (PCMPolynomialClock.spec d) 0 s a w v x y z
  else if s < backO d then phase (layout d) PCMInitPacked.spec (initO d) (s-initO d) a w v x y z
  else if s < simO d then phase (layout d) PCMRewindTwin.spec (backO d) (s-backO d) a w v x y z
  else phase (layout d) (PCMTimedSimulator.spec P) (simO d) (s-simO d) a w v x y z

def LegalAction (q : Nat) (r : Action) : Prop :=
  r.dest≤q+1 ∧ r.inputMove<3 ∧ r.write1<3 ∧ r.move1<3 ∧ r.write2<3 ∧ r.move2<3 ∧
    r.write3<3 ∧ r.move3<3 ∧ r.write4<3 ∧ r.move4<3 ∧ r.write5<3 ∧ r.move5<3

theorem phase_legal (M : Layout) (Q : PCMDecisionTwin.Spec) (o q s a w v x y z : Nat)
    (hO:o+Q.q≤q) (hs:s<Q.q) (ha:a<4) (hw:w<3) (hv:v<3) (hx:x<3) (hy:y<3) (hz:z<3) :
    LegalAction q (phase M Q o s a w v x y z) := by
  cases M with
  | first=>
    obtain ⟨hd,hi,h1,h2,h3,h4⟩:=Q.legal s a w v hs ha hw hv
    simp [phase,embed,LegalAction,hi,h1,h2,h3,h4,hx,hy,hz];omega
  | second=>
    obtain ⟨hd,hi,h1,h2,h3,h4⟩:=Q.legal s a x w hs ha hx hw
    simp [phase,embed,LegalAction,hi,h1,h2,h3,h4,hv,hy,hz];omega
  | third=>
    obtain ⟨hd,hi,h1,h2,h3,h4⟩:=Q.legal s a x v hs ha hx hv
    simp [phase,embed,LegalAction,hi,h1,h2,h3,h4,hw,hy,hz];omega

def spec (P : Source) (d : Nat) : PCMDecisionFull.Spec where
  q:=q P d
  action:=action P d
  pos:=by unfold q simO backO;have:0 < initO d:=(PCMPolynomialClock.spec d).pos;omega
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    change LegalAction (q P d) (action P d s a w v x y z)
    unfold action
    split
    · rename_i h
      exact phase_legal _ _ _ _ _ _ _ _ _ _ _ (by change 0+initO d≤q P d;unfold q simO backO;omega) h ha hw hv hx hy hz
    · split
      · rename_i h1 h2
        exact phase_legal _ _ _ _ _ _ _ _ _ _ _ (by change backO d≤q P d;unfold q simO;omega)
          (by unfold backO at h2;omega) ha hw hv hx hy hz
      · split
        · rename_i h1 h2 h3
          exact phase_legal _ _ _ _ _ _ _ _ _ _ _ (by change simO d≤q P d;unfold q;omega)
            (by unfold simO at h3;omega) ha hw hv hx hy hz
        · rename_i h1 h2 h3
          exact phase_legal _ _ _ _ _ _ _ _ _ _ _ (by unfold q;omega)
            (by unfold q at hs;omega) ha hw hv hx hy hz

theorem timer_at (P : Source) (d : Nat) :
    RuleAt (spec P d) (PCMPolynomialClock.spec d) .first 0 := by
  refine ⟨by change 0+initO d≤q P d;unfold q simO backO;omega,?_⟩
  intro s a w v x y z hs ha hw hv hx hy hz
  simp [spec,action,initO,hs,phase]

theorem init_at (P : Source) (d : Nat) :
    RuleAt (spec P d) PCMInitPacked.spec (layout d) (initO d) := by
  refine ⟨by change backO d≤q P d;unfold q simO;omega,?_⟩
  intro s a w v x y z hs ha hw hv hx hy hz
  have h1:¬initO d+s < initO d:=by omega
  have h2:initO d+s < backO d:=by unfold backO;omega
  have h3:initO d+s-initO d=s:=by omega
  cases he:layout d <;> simp [spec,action,he,h1,h2,h3,phase]

theorem back_at (P : Source) (d : Nat) :
    RuleAt (spec P d) PCMRewindTwin.spec (layout d) (backO d) := by
  refine ⟨by change simO d≤q P d;unfold q;omega,?_⟩
  intro s a w v x y z hs ha hw hv hx hy hz
  have h1:¬backO d+s < initO d:=by unfold backO;omega
  have h2:¬backO d+s < backO d:=by omega
  have h3:backO d+s < simO d:=by unfold simO;omega
  have h4:backO d+s-backO d=s:=by omega
  cases he:layout d <;> simp [spec,action,he,h1,h2,h3,h4,phase]

theorem sim_at (P : Source) (d : Nat) :
    RuleAt (spec P d) (PCMTimedSimulator.spec P) (layout d) (simO d) := by
  refine ⟨by change simO d+(PCMTimedSimulator.spec P).q≤q P d;exact Nat.le_refl _,?_⟩
  intro s a w v x y z hs ha hw hv hx hy hz
  have h1:¬simO d+s < initO d:=by unfold simO backO;omega
  have h2:¬simO d+s < backO d:=by unfold simO;omega
  have h3:¬simO d+s < simO d:=by omega
  have h4:simO d+s-simO d=s:=by omega
  cases he:layout d <;> simp [spec,action,he,h1,h2,h3,h4,phase]

theorem timer_lift (d T L : Nat) :
    lift .first 0 T 0 (zeroTape T)
      (PCMPolynomialClock.oriented d T (initO d) 0 1 1 (tape T L) (tape T 0))=
      cfg3 (layout d) T (initO d) 0 0 1 1 (zeroTape T) (tape T L) (tape T 0) := by
  by_cases he:d%2=0 <;> simp [layout,PCMPolynomialClock.oriented,he,PCMTwinEmbed.lift,cfg3,PCMDecisionTwin.cfg]

theorem lift_state (M : Layout) (o T m : Nat) (C : List Nat) (c : Config) :
    (lift M o T m C c).state=o+c.state := by cases M <;> rfl

theorem full_run (P : Source) (d : Nat) (F : Word) (T : Nat)
    (hT:offset 0 ((F.length+2)^d) 5≤T) :
    let b:=F.length+2
    let L:=b^d
    ∃ t c,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 ∧
      iter (step .decision (some (code (spec P d))) F) (initial .decision (some (code (spec P d))) T) t=c ∧
      c.state=if (PCMSimulatedPrefix.srcRun P F L L).state==P.q then q P d else q P d+1 := by
  intro b L
  have hLT:L<T:=by change offset 0 L 5≤T at hT;unfold offset at hT;omega
  let A:=zeroTape T
  let E:=tape T 0
  let B:=tape T L
  let Z:=PCMInitPacked.blankPack T L 5
  let f:=step .decision (some (code (spec P d))) F
  let c0:=cfg3 .first T 0 0 0 0 0 A A A
  have gA:Good A:=zero_good T
  have gB:Good B:=tape_good T L
  have gE:Good E:=tape_good T 0
  have gZ:Good Z:=PCMInitPacked.good _ _ _
  have htRun:PCMTwinEmbed.run (PCMPolynomialClock.spec d) F (PCMDecisionTwin.cfg T 0 0 0 0 A A) (PCMPolynomialClock.elapsed b d)=
      PCMPolynomialClock.oriented d T (initO d) 0 1 1 B E :=
    PCMPolynomialClock.allStages d d F T (by omega) hLT
  have htTerm:(PCMPolynomialClock.spec d).q≤
      (PCMTwinEmbed.run (PCMPolynomialClock.spec d) F (PCMDecisionTwin.cfg T 0 0 0 0 A A) (PCMPolynomialClock.elapsed b d)).state := by
    rw [htRun]
    unfold PCMPolynomialClock.oriented
    split <;> exact Nat.le_refl _
  obtain ⟨t1,ht1,hr1⟩:=PCMTwinEmbed.until_terminal (spec P d) (PCMPolynomialClock.spec d) .first 0
    (timer_at P d) F T 0 0 0 0 0 A A A gA gA gA (PCMPolynomialClock.elapsed b d) htTerm
  rw [htRun,timer_lift] at hr1
  have hiRun:PCMTwinEmbed.run PCMInitPacked.spec F (PCMDecisionTwin.cfg T 0 0 0 1 A B) (15*L+31)=
      PCMDecisionTwin.cfg T PCMInitPacked.spec.q 0 (offset 0 L 5) 1 Z B := (PCMInitPacked.five_init F T L hT).1
  have pack:PCMFiveSector.Packed Z 0 L (fun _=>0) (fun _ _=>0):=(PCMInitPacked.five_init F T L hT).2
  have hiTerm:PCMInitPacked.spec.q≤(PCMTwinEmbed.run PCMInitPacked.spec F (PCMDecisionTwin.cfg T 0 0 0 1 A B) (15*L+31)).state:=by
    rw [hiRun];exact Nat.le_refl _
  obtain ⟨t2,ht2,hr2⟩:=PCMTwinEmbed.until_terminal (spec P d) PCMInitPacked.spec (layout d) (initO d)
    (init_at P d) F T 0 0 0 1 1 A B E gA gB gE (15*L+31) hiTerm
  rw [hiRun,PCMTwinEmbed.lift_cfg] at hr2
  have hbRun:PCMTwinEmbed.run PCMRewindTwin.spec F (PCMDecisionTwin.cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)=
      PCMDecisionTwin.cfg T PCMRewindTwin.spec.q 0 0 1 Z B:=PCMRewindTwin.rewind_all F T 0 L Z _ _ pack
  have hbTerm:PCMRewindTwin.spec.q≤(PCMTwinEmbed.run PCMRewindTwin.spec F
    (PCMDecisionTwin.cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)).state:=by rw [hbRun];exact Nat.le_refl _
  obtain ⟨t3,ht3,hr3⟩:=PCMTwinEmbed.until_terminal (spec P d) PCMRewindTwin.spec (layout d) (backO d)
    (back_at P d) F T 0 0 (offset 0 L 5) 1 1 Z B E gZ gB gE (10*L+31) hbTerm
  rw [hbRun,PCMTwinEmbed.lift_cfg] at hr3
  obtain ⟨t4,v,ht4,hr4,hv⟩:=PCMTimedSimulator.exact_stop P F T 0 L Z pack hLT
  have hterm:(PCMTimedSimulator.spec P).q≤(PCMTwinEmbed.run (PCMTimedSimulator.spec P) F
      (PCMDecisionTwin.cfg T 0 0 0 1 Z B) t4).state:=by
    unfold PCMTwinEmbed.run
    rw [hr4,hv];split <;> omega
  obtain ⟨t5,ht5,hr5⟩:=PCMTwinEmbed.until_terminal (spec P d) (PCMTimedSimulator.spec P) (layout d) (simO d)
    (sim_at P d) F T 0 0 0 1 1 Z B E gZ gB gE t4 hterm
  unfold PCMTwinEmbed.run at hr5
  rw [hr4] at hr5
  have h12:iter f c0 (t1+t2)=cfg3 (layout d) T (backO d) 0 (offset 0 L 5) 1 1 Z B E:=by
    rw [iter_add f c0 t1 t2,hr1]
    simpa [offset] using hr2
  have h123:iter f c0 (t1+t2+t3)=cfg3 (layout d) T (simO d) 0 0 1 1 Z B E:=by
    rw [iter_add f c0 (t1+t2) t3,h12]
    simpa [offset] using hr3
  refine ⟨t1+t2+t3+t5,lift (layout d) (simO d) T 1 E v,by omega,?_,?_⟩
  · rw [initial_cfg]
    change iter f c0 _=_
    rw [iter_add f c0 (t1+t2+t3) t5,h123]
    exact hr5
  · rw [lift_state,hv]
    split <;> rfl

theorem wrapper_bound (b d : Nat) (hb:2≤b) :
    let L:=b^d
    let T:=b^(2*d+13)
    offset 0 L 5≤T ∧
    PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤T := by
  intro L T
  let T0:=b^(2*d+4)
  obtain ⟨hTimer,hL⟩:=PCMPolynomialClock.horizon_bound b d hb
  change PCMPolynomialClock.elapsed b d≤T0 at hTimer
  change L<T0 at hL
  have hp:0<T0:=Nat.pow_pos (by omega)
  have hL2:L*L≤T0:=by
    dsimp [L,T0]
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hfactor:512*T0≤T:=by
    have hpow:512≤b^9:=Nat.pow_le_pow_left hb 9
    have hm:=Nat.mul_le_mul_right T0 hpow
    change _≤b^(2*d+13)
    rw [show b^(2*d+13)=b^9*T0 by dsimp [T0];rw [←Nat.pow_add];congr 1;omega]
    exact hm
  have hm:L*(40*L+152)=40*(L*L)+152*L:=by
    rw [Nat.mul_add,show L*(40*L)=40*(L*L) by ac_rfl,show L*152=152*L by ac_rfl]
  constructor
  · unfold offset; rw [Nat.mul_add]; omega
  · rw [hm];omega

def routine (P : PCMDecisionFull.Spec) (e : Nat) : Routine :=
  ⟨ATG.PaperII.Loader.markedCode .decision (code P),List.replicate e false⟩

/-- Actual generic full five-work source decision wrapper. The
original fixed degree e+1 remains the exact inclusive source cutoff;
larger polynomial physical clock pays real compilation overhead. -/
theorem clock_preserving (P : Source) (e : Nat) (F : Word) :
    decisionValue (routine (spec P (e+1)) (2*(e+1)+12)) (mark F)=
      decisionValue (routine P e) (mark F) := by
  let d:=e+1
  let b:=F.length+2
  let L:=b^d
  let T:=b^(2*d+13)
  obtain ⟨hcap,hbound⟩:=wrapper_bound b d (by dsimp [b];omega)
  obtain ⟨t,c,ht,hr,hv⟩:=full_run P d F T hcap
  have htT:t≤T:=ht.trans hbound
  have hterm:(code (spec P d)).q≤c.state := by
    change q P d≤c.state;rw [hv];split <;> omega
  let f:=step .decision (some (code (spec P d))) F
  let c0:=initial .decision (some (code (spec P d))) T
  have hf:iter f c (T-t)=c:=by
    induction (T-t) with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterm
  have hfull:iter f c0 T=c:=by
    rw [show T=t+(T-t) by omega,iter_add f c0 t (T-t)]
    change iter f (iter (step .decision (some (code (spec P d))) F) (initial .decision (some (code (spec P d))) T) t) (T-t)=_
    rw [hr];exact hf
  rw [iter_chain] at hfull
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (code (spec P d)) (code_legal (spec P d))
  have hp' := ATG.PaperII.Loader.serialize_exact .decision (code P) (code_legal P)
  have hactual : actualLast .decision (routine (spec P d) (2*d+12)).code (mark F) (routine (spec P d) (2*d+12)).degree=
      some (code (spec P d),c) := by
    simp only [routine,Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
    exact congrArg (fun v=>some (code (spec P d),v)) hfull
  have hsource : actualLast .decision (routine P e).code (mark F) (routine P e).degree=
      some (code P,PCMSimulatedPrefix.srcRun P F L L) := by
    simp only [routine,Routine.degree,List.length_replicate,actualLast,hp',unmark_mark,Bind.bind,Option.bind]
    unfold PCMSimulatedPrefix.srcRun
    rw [iter_chain]
  unfold decisionValue
  rw [hactual,hsource]
  change (c.state==q P d)=((PCMSimulatedPrefix.srcRun P F L L).state==P.q)
  rw [hv]
  cases h:((PCMSimulatedPrefix.srcRun P F L L).state==P.q)
  · simp [beq_eq_false_iff_ne]
  · simp

#print axioms timer_at
#print axioms init_at
#print axioms back_at
#print axioms sim_at
#print axioms full_run
#print axioms wrapper_bound
#print axioms clock_preserving
end ATG.PaperII.PCMFullClockWrapper
