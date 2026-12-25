import PaperIIPCMRemaining1050

/-! Additional ordinary native Boolean and raw word closure. Complement
must invert *the old-clock total verdict*, including timeout/malformed
defaults. The already verified exact stopped two-work compiler gives
a genuinely terminal source; invert it through one additional actual
native terminal handler. No unsound direct swap of a timeout. -/
namespace ATG.PaperII.PCMBooleanClosure
open PaperI.Native PCMClocked PCMKernelClosure PCMDecisionTwin
open PCMClockSplice (Good zeroTape zero_good read_good)
open PCMCutoff (iter iter_add iter_chain)

def q (P : Spec) := P.q+2

def action (P : Spec) (s a w v : Nat) : Action :=
  if s<P.q then P.action s a w v
  else if s=P.q then ⟨q P+1,1,w,1,v,1⟩
  else ⟨q P,1,w,1,v,1⟩

def spec (P : Spec) : Spec where
  q:=q P
  action:=action P
  pos:=by unfold q;omega
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=P.legal s a w v h ha hw hv
      simp [hi,h1,h2,h3,h4,q];omega
    · split <;> simp [hw,hv,q]

theorem phaseAt (P : Spec) : PCMReuseTwin.RuleAt (spec P) P false 0 := by
  refine ⟨by change 0+P.q≤q P;unfold q;omega,?_⟩
  intro s a w v hs ha hw hv
  simp [spec,action,hs,PCMReuseTwin.embed]

theorem handler (P : Spec) (F : Word) (T s h k l : Nat) (A B : List Nat)
    (hs:P.q≤s) (hs':s≤P.q+1) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .decision (some (code (spec P))) F (cfg T s h k l A B)=
      cfg T (if s==P.q then q P+1 else q P) h k l A B := by
  have hq:s<(spec P).q:=by change s<q P;unfold q;omega
  rw [step_live _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)]
  have hc:s=P.q ∨ s=P.q+1:=by omega
  rcases hc with rfl|rfl
  · simp [spec,action,moveInput,moveHead,hh]
  · have hb:(P.q+1==P.q)=false:=beq_eq_false_iff_ne.mpr (by omega)
    simp [spec,action,show ¬P.q+1<P.q by omega,moveInput,moveHead,hh,hb]

theorem negateRun (P : Spec) (F : Word) (T n : Nat) (b : Bool)
    (hterm:(PCMQuadConjunction.drun P F T n).state=if b then P.q else P.q+1) :
    ∃ t z,t≤n+1 ∧
      iter (step .decision (some (code (spec P))) F) (initial .decision (some (code (spec P))) T) t=z ∧
      z.state=if b then q P+1 else q P := by
  let A:=zeroTape T
  have gA:Good A:=zero_good T
  have hP:P.q≤(PCMQuadConjunction.drun P F T n).state:=by rw [hterm];split <;> omega
  obtain ⟨t,ht,hr⟩:=PCMReuseTwin.until_terminal (spec P) P false 0 (phaseAt P) F T 0 0 0 0 A A gA gA n hP
  obtain ⟨s,h,k,l,X,Y,hcfg,hs,hh,gX,gY⟩:=PCMQuadConjunction.shape_bound P F T n
  change PCMQuadConjunction.drun P F T n=cfg T s h k l X Y at hcfg
  have hS:s=if b then P.q else P.q+1:=by rw [hcfg] at hterm;exact hterm
  change iter (step .decision (some (code (spec P))) F) (cfg T 0 0 0 0 A A) t=
    PCMReuseTwin.lift false 0 T (PCMQuadConjunction.drun P F T n) at hr
  rw [hcfg,PCMReuseTwin.lift_cfg] at hr
  have hr':iter (step .decision (some (code (spec P))) F) (cfg T 0 0 0 0 A A) t=cfg T s h k l X Y:=by
    simpa [PCMReuseTwin.cfg2] using hr
  refine ⟨t+1,cfg T (if s==P.q then q P+1 else q P) h k l X Y,by omega,?_,?_⟩
  · rw [initial_cfg,iter]
    change step .decision (some (code (spec P))) F (iter (step .decision (some (code (spec P))) F) (cfg T 0 0 0 0 A A) t)=_
    rw [hr']
    exact handler P F T s h k l X Y (by rw [hS];split <;> omega) hs hh gX gY
  · change (if s==P.q then q P+1 else q P)=(if b then q P+1 else q P)
    rw [hS]
    cases b
    · have hb:(P.q+1==P.q)=false:=beq_eq_false_iff_ne.mpr (by omega)
      rw [show (if false = true then P.q else P.q+1)=P.q+1 by rfl,hb]
    · simp

theorem actualLast_twin (P : Spec) (e : Nat) (F : Word) :
    let T:=(F.length+2)^(e+1)
    actualLast .decision (routine P e).code (mark F) (routine P e).degree=
      some (code P,iter (step .decision (some (code P)) F) (initial .decision (some (code P)) T) T) := by
  intro T
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (code P) (code_legal P)
  simp only [routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
  rw [iter_chain]

theorem negateSource (P : PCMDecisionFull.Spec) (e : Nat) (F : Word) :
    let d:=e+1
    let Q:=PCMTwoClockWrapper.spec P d
    decisionValue (routine (spec Q) (2*d+13)) (mark F)=
      !(decisionValue (PCMFullClockWrapper.routine P e) (mark F)) := by
  intro d Q
  let b:=F.length+2
  let L:=b^d
  let T:=b^(2*d+14)
  let R:=spec Q
  have hb:2≤b:=by dsimp [b];omega
  obtain ⟨hcap,hbound⟩:=PCMRunSearchFull.cap_bound b d hb
  obtain ⟨t,c,ht,hr,hv⟩:=PCMTwoClockWrapper.full_run P d F T hcap
  change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at ht
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15≤T at hbound
  have hrun:PCMQuadConjunction.drun Q F T t=c:=by rw [initial_cfg] at hr;exact hr
  let w:Bool:=(PCMSimulatedPrefix.srcRun P F L L).state==P.q
  have hterm:(PCMQuadConjunction.drun Q F T t).state=if w then Q.q else Q.q+1:=by rw [hrun];exact hv
  obtain ⟨n,z,hn,hrun',hs⟩:=negateRun Q F T t w hterm
  have hnT:n≤T:=by omega
  let f:=step .decision (some (code R)) F
  let z0:=initial .decision (some (code R)) T
  have hterminal:(code R).q≤z.state:=by change q Q≤z.state;rw [hs];split <;> omega
  have hf:∀ n,iter f z n=z:=by intro n;induction n with
    | zero=>rfl
    | succ n ih=>rw [iter,ih];exact terminal_frozen hterminal
  have hfull:iter f z0 T=z:=by
    conv_lhs => arg 3;rw [show T=n+(T-n) by omega]
    rw [iter_add]
    rw [hrun',hf]
  have ha:actualLast .decision (routine R (2*d+13)).code (mark F) (routine R (2*d+13)).degree=some (code R,z):=by
    rw [actualLast_twin]
    change some (code R,iter f z0 T)=some (code R,z)
    rw [hfull]
  rw [decisionValue,ha,PCMConjunctionFull.source_value]
  change (z.state==q Q)=(!w)
  rw [hs]
  cases w
  · simp
  · change (q Q+1==q Q)=false
    exact beq_eq_false_iff_ne.mpr (by omega)

theorem complement (f : Word→Bool) (hf:BRep f) : BRep (fun F=> !f F) := by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨P,e,hP⟩:=PCMConjunctionFull.source_choice r
  let d:=e+1
  let Q:=PCMTwoClockWrapper.spec P d
  refine ⟨routine (spec Q) (2*d+13),fun F=>?_⟩
  rw [negateSource,hP,hr]

theorem disjunction (f g : Word→Bool) (hf:BRep f) (hg:BRep g) : BRep (fun F=>f F || g F) := by
  have h:=complement _ (PCMConjunctionFull.conjunction _ _ (complement _ hf) (complement _ hg))
  have he:(fun F=> !( !f F && !g F))=(fun F=>f F || g F):=by
    funext F;cases f F <;> cases g F <;> decide
  rw [←he];exact h

theorem appendWord (f g : Word→Word) (hf:WRep f) (hg:WRep g) : WRep (fun F=>f F++g F) := by
  have h:=PCMTotalSerial.append _ _ (PCMPairTransforms.field_total f hf) (PCMNormalizeSearch.normalize_WRep hg)
  have he:(fun F=>f F++mark (g F))=(fun F=>mark (f F++g F)):=by funext F;simp [mark,List.append_assoc]
  rw [he] at h
  exact PCMTotalSerial.to_WRep _ h

#print axioms negateRun
#print axioms negateSource
#print axioms complement
#print axioms disjunction
#print axioms appendWord
end ATG.PaperII.PCMBooleanClosure
