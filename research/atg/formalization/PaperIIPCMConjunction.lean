import PaperIIPCMDecisionTwin

/-! Actual serial conjunction of already clock-terminal one-work Boolean
routines. Private physical work tapes are distinct; the input head is
rewound to its genuine left sentinel before source 2 begins. Neither
source may be granted extra time merely because the wrapper clock is larger. -/
namespace ATG.PaperII.PCMConjunction
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMDecisionTwin
open PCMBoolWord (drun cfg_data prefix_state source_state frozen_drun)
open PCMCutoff (iter iter_add iter_shift)

abbrev Source := PCMDecisionCounter.Spec

def q (P Q : Source) := P.q+2+Q.q

def action (P Q : Source) (s a w v : Nat) : Action :=
  if s<P.q then
    let r:=P.action s a w
    ⟨r.dest,r.inputMove,r.write,r.workMove,v,1⟩
  else if s=P.q then
    if a=0 then ⟨P.q+2,1,w,1,v,1⟩ else ⟨P.q,0,w,1,v,1⟩
  else if s=P.q+1 then ⟨q P Q+1,1,w,1,v,1⟩
  else
    let r:=Q.action (s-(P.q+2)) a v
    ⟨P.q+2+r.dest,r.inputMove,w,1,r.write,r.workMove⟩

def spec (P Q : Source) : PCMDecisionTwin.Spec where
  q := q P Q
  action := action P Q
  pos := by simp [q]
  legal := by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,hwr,hm⟩ := P.legal s a w h ha hw
      simp [hi,hwr,hm,hv,q]; omega
    · split
      · split <;> simp [q,hw,hv] <;> omega
      · split
        · simp [hw,hv]
        · rename_i h1 h2
          have hq : s-(P.q+2)<Q.q := by unfold q at hs; omega
          obtain ⟨hd,hi,hwr,hm⟩ := Q.legal _ a v hq ha hv
          simp [q,hi,hwr,hm,hw]; omega

def crun (P Q : Source) (F : Word) (T t : Nat) : Config :=
  iter (step .decision (some (code (spec P Q))) F)
    (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)) t

def lift1 (T : Nat) (c : Config) : Config :=
  cfg T c.state c.inputHead (c.workHeads.getD 0 0) 0 (c.workCells.getD 0 [])
    (List.replicate (T+1) 0)

def lift2 (P : Source) (T k : Nat) (tape : List Nat) (c : Config) : Config :=
  cfg T (P.q+2+c.state) c.inputHead k (c.workHeads.getD 0 0) tape (c.workCells.getD 0 [])

theorem readBound (tape : List Nat) (k : Nat) (h : ∀ w∈tape,w<3) :
    tape.getD k 0<3 := by
  by_cases hk:k<tape.length
  · exact h _ (PaperI.Native.getD_mem hk)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (by omega : tape.length≤k)]

theorem firstStep (P Q : Source) (F : Word) (T s h k : Nat) (tape : List Nat)
    (hs:s<P.q) (hw:tape.getD k 0<3) :
    step .decision (some (code (spec P Q))) F
      (lift1 T (PCMDecisionCounter.cfg T s h k tape)) =
    lift1 T (step .decision (some (PCMDecisionCounter.code P)) F (PCMDecisionCounter.cfg T s h k tape)) := by
  change step .decision (some (code (spec P Q))) F
    (cfg T s h k 0 tape (List.replicate (T+1) 0)) = _
  rw [step_live _ _ _ _ _ _ _ _ _ (by simp [spec,q];omega) hw (by simp),
    PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs hw]
  simp [lift1,PCMDecisionCounter.cfg,spec,action,hs,moveHead]

theorem firstMirror (P Q : Source) (F : Word) (T t : Nat)
    (h : ∀ j<t,(drun P F T j).state<P.q) :
    crun P Q F T t=lift1 T (drun P F T t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hm := ih (fun j hj=>h j (by omega))
    obtain ⟨s,hp,k,tape,he,hs,hh,hw⟩ := cfg_data P F T t
    have hl := h t (by omega)
    rw [he] at hl
    change s<P.q at hl
    change step .decision (some (code (spec P Q))) F (crun P Q F T t) =
      lift1 T (step .decision (some (PCMDecisionCounter.code P)) F (drun P F T t))
    rw [hm,he]
    exact firstStep _ _ _ _ _ _ _ _ hl (readBound _ _ hw)

theorem rewindStep (P Q : Source) (F : Word) (T h k : Nat) (tape : List Nat)
    (hh:0<h) (hF:h≤F.length+1) (hw:tape.getD k 0<3) :
    step .decision (some (code (spec P Q))) F
      (cfg T P.q h k 0 tape (List.replicate (T+1) 0))=
      cfg T P.q (h-1) k 0 tape (List.replicate (T+1) 0) := by
  rw [step_live _ _ _ _ _ _ _ _ _ (by simp [spec,q];omega) hw (by simp)]
  simp [spec,action,PCMFiniteClock.input_nonleft hh,moveInput,moveHead,
    Nat.min_eq_right (show h-1≤F.length+1 by omega)]

theorem rewind (P Q : Source) (F : Word) (T h k : Nat) (tape : List Nat)
    (hF:h≤F.length+1) (hw:tape.getD k 0<3) :
    iter (step .decision (some (code (spec P Q))) F)
      (cfg T P.q h k 0 tape (List.replicate (T+1) 0)) h=
      cfg T P.q 0 k 0 tape (List.replicate (T+1) 0) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [iter_shift,rewindStep _ _ _ _ _ _ _ (by omega) (by omega) hw]
    exact ih (by omega)

theorem enter (P Q : Source) (F : Word) (T k : Nat) (tape : List Nat)
    (hw:tape.getD k 0<3) :
    step .decision (some (code (spec P Q))) F (cfg T P.q 0 k 0 tape (List.replicate (T+1) 0))=
      cfg T (P.q+2) 0 k 0 tape (List.replicate (T+1) 0) := by
  rw [step_live _ _ _ _ _ _ _ _ _ (by simp [spec,q];omega) hw (by simp)]
  simp [spec,action,inputSymbol,moveInput,moveHead]

theorem reject (P Q : Source) (F : Word) (T h k : Nat) (tape : List Nat)
    (hh:h≤F.length+1) (hw:tape.getD k 0<3) :
    step .decision (some (code (spec P Q))) F
      (cfg T (P.q+1) h k 0 tape (List.replicate (T+1) 0))=
      cfg T ((spec P Q).q+1) h k 0 tape (List.replicate (T+1) 0) := by
  rw [step_live _ _ _ _ _ _ _ _ _ (by simp [spec,q];omega) hw (by simp)]
  simp [spec,action,show ¬P.q+1<P.q by omega,
    moveInput,moveHead,Nat.min_eq_right hh]

theorem secondStep (P Q : Source) (F : Word) (T k s h l : Nat) (tape tape2 : List Nat)
    (hw:tape.getD k 0<3) (hv:tape2.getD l 0<3) :
    step .decision (some (code (spec P Q))) F
      (lift2 P T k tape (PCMDecisionCounter.cfg T s h l tape2)) =
    lift2 P T k tape
      (step .decision (some (PCMDecisionCounter.code Q)) F (PCMDecisionCounter.cfg T s h l tape2)) := by
  by_cases hs:s<Q.q
  · change step .decision (some (code (spec P Q))) F
      (cfg T (P.q+2+s) h k l tape tape2) = _
    rw [step_live _ _ _ _ _ _ _ _ _ (by simp [spec,q];omega) hw hv,
      PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs hv]
    simp [lift2,PCMDecisionCounter.cfg,spec,action,show ¬P.q+2+s<P.q by omega,
      show P.q+2+s≠P.q by omega,show P.q+2+s≠P.q+1 by omega,
      moveHead]
  · rw [terminal_frozen (show (code (spec P Q)).q≤(lift2 P T k tape (PCMDecisionCounter.cfg T s h l tape2)).state by
      change q P Q≤P.q+2+s; unfold q; omega),
      terminal_frozen (show (PCMDecisionCounter.code Q).q≤(PCMDecisionCounter.cfg T s h l tape2).state by
      change Q.q≤s; omega)]

theorem secondMirror (P Q : Source) (F : Word) (T k t : Nat) (tape : List Nat) (hw:tape.getD k 0<3) :
    iter (step .decision (some (code (spec P Q))) F)
      (cfg T (P.q+2) 0 k 0 tape (List.replicate (T+1) 0)) t =
      lift2 P T k tape (drun Q F T t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter,ih]
    obtain ⟨s,h,l,tape2,he,hs,hh,hv⟩ := cfg_data Q F T t
    change step .decision (some (code (spec P Q))) F (lift2 P T k tape (drun Q F T t)) =
      lift2 P T k tape (step .decision (some (PCMDecisionCounter.code Q)) F (drun Q F T t))
    rw [he]
    exact secondStep _ _ _ _ _ _ _ _ _ _ hw (readBound _ _ hv)

theorem combinedRun (P Q : Source) (F : Word) (T t u : Nat)
    (hP:P.q≤(drun P F T t).state) (hQ:Q.q≤(drun Q F T u).state) :
    ∃ n h k l tape tape2, n≤t+u+F.length+2 ∧
      crun P Q F T n=
        cfg T (if ((drun P F T t).state==P.q && (drun Q F T u).state==Q.q)
          then (spec P Q).q else (spec P Q).q+1) h k l tape tape2 := by
  let E := fun j => P.q≤(drun P F T j).state
  have hE : ∃ j,E j := ⟨t,hP⟩
  let j:=Nat.find hE
  have hj:j≤t:=Nat.find_min' hE hP
  have hjE : E j:=Nat.find_spec hE
  have pre : ∀ i<j,(drun P F T i).state<P.q := by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn; omega
  obtain ⟨s,h,k,tape,he,hs,hh,hw⟩:=cfg_data P F T j
  have hterm : P.q≤s := by simpa [E,he,PCMDecisionCounter.cfg] using hjE
  have hsP : drun P F T t=drun P F T j := by
    rw [show t=j+(t-j) by omega,frozen_drun P F T j (t-j) hjE]
  have hm:=firstMirror P Q F T j pre
  rw [he] at hm
  change crun P Q F T j=cfg T s h k 0 tape (List.replicate (T+1) 0) at hm
  have hread := readBound tape k hw
  have hcases:s=P.q ∨ s=P.q+1:=by omega
  rcases hcases with hyes|hno
  · subst s
    let f:=step .decision (some (code (spec P Q))) F
    let c0:=cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)
    have h1 : crun P Q F T (j+h)=cfg T P.q 0 k 0 tape (List.replicate (T+1) 0) := by
      change iter f c0 (j+h)=_
      rw [iter_add f c0 j h]
      change iter f (crun P Q F T j) h=_
      rw [hm]; exact rewind _ _ _ _ _ _ _ hh hread
    have h2 : crun P Q F T ((j+h)+1)=cfg T (P.q+2) 0 k 0 tape (List.replicate (T+1) 0) := by
      change f (crun P Q F T (j+h))=_
      rw [h1]; exact enter _ _ _ _ _ _ hread
    have h3 : crun P Q F T (((j+h)+1)+u)=lift2 P T k tape (drun Q F T u) := by
      change iter f c0 (((j+h)+1)+u)=_
      rw [iter_add f c0 ((j+h)+1) u]
      change iter f (crun P Q F T ((j+h)+1)) u=_
      rw [h2]; exact secondMirror _ _ _ _ _ _ _ hread
    obtain ⟨s2,h2',l,tape2,he2,hs2,hh2,hw2⟩:=cfg_data Q F T u
    rw [he2] at hQ
    change Q.q≤s2 at hQ
    refine ⟨j+h+1+u,h2',k,l,tape,tape2,by omega,?_⟩
    rw [h3,hsP,he,he2]
    have hcases2:s2=Q.q ∨ s2=Q.q+1:=by omega
    rcases hcases2 with rfl|rfl
    · simp [lift2,PCMDecisionCounter.cfg,spec,q]
    · simp [lift2,PCMDecisionCounter.cfg,spec,q,Nat.add_assoc,show (Q.q+1==Q.q)=false from by simp [beq_eq_false_iff_ne]]
  · subst s
    refine ⟨j+1,h,k,0,tape,List.replicate (T+1) 0,by omega,?_⟩
    rw [hsP,he]
    change step .decision (some (code (spec P Q))) F (crun P Q F T j)=_
    rw [hm,reject _ _ _ _ _ _ _ hh hread]
    simp [PCMDecisionCounter.cfg,show (P.q+1==P.q)=false from by simp [beq_eq_false_iff_ne]]

theorem conjunction_rep (P Q : Source) (d e : Nat)
    (termP : ∀ F : Word, let t:=(F.length+2)^(d+1); P.q≤(drun P F t t).state)
    (termQ : ∀ F : Word, let t:=(F.length+2)^(e+1); Q.q≤(drun Q F t t).state) :
    BRep (fun F => decisionValue (PCMDecisionCounter.routine P d) (mark F) &&
      decisionValue (PCMDecisionCounter.routine Q e) (mark F)) := by
  let D := max d e + 2
  refine ⟨routine (spec P Q) D,fun F => ?_⟩
  let b:=F.length+2
  let t:=b^(d+1)
  let u:=b^(e+1)
  let M:=b^(max d e+1)
  let T:=b^(D+1)
  have hb : 2≤b := by dsimp [b];omega
  have hM : b≤M := by dsimp [M]; rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have ht : t≤M := Nat.pow_le_pow_right (by omega : 0<b) (by omega)
  have hu : u≤M := Nat.pow_le_pow_right (by omega : 0<b) (by omega)
  have hT : 4*M≤T := by
    calc
      _ ≤ b^2*M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)
      _ = T := by dsimp [M,T,D]; rw [←Nat.pow_add]; congr 1; omega
  have hstateP:=prefix_state P F t T (by omega)
  have hstateQ:=prefix_state Q F u T (by omega)
  have hp : P.q≤(drun P F T t).state := by rw [←hstateP]; exact termP F
  have hq : Q.q≤(drun Q F T u).state := by rw [←hstateQ]; exact termQ F
  obtain ⟨n,h,k,l,tape,tape2,hn,hr⟩:=combinedRun P Q F T t u hp hq
  change decisionValue (routine (spec P Q) D) (mark F)=_
  have hvalue : decisionValue (routine (spec P Q) D) (mark F) =
    ((drun P F T t).state==P.q && (drun Q F T u).state==Q.q) :=
    routine_correct (spec P Q) D F n h k l tape tape2 _ (by change n≤T; dsimp [b] at *; omega) hr
  rw [hvalue,←hstateP,←hstateQ]
  exact congrArg₂ Bool.and (source_state P F d).symm (source_state Q F e).symm

#print axioms firstMirror
#print axioms rewind
#print axioms secondMirror
#print axioms combinedRun
#print axioms conjunction_rep
end ATG.PaperII.PCMConjunction
