import PaperIIPCMTimedSimulator

/-! Literal embedding of a two-work native decision phase into a
larger physical five-work table. The three layouts reserve the
three active physical tapes for timer generation, packed init and
source simulation, with an inactive tape genuinely preserved.
Transfer stops at the first actual phase terminal, not a guessed
or enlarged phase horizon. -/
namespace ATG.PaperII.PCMTwinEmbed
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good read_good set_good zeroTape zero_good)
open PCMCutoff (iter iter_add)

inductive Layout where
  | first
  | second
  | third
  deriving DecidableEq

def embed (M : Layout) (o : Nat) (r : PCMDecisionTwin.Action) (extra y z : Nat) : Action :=
  match M with
  | .first => ⟨o+r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,extra,1,y,1,z,1⟩
  | .second => ⟨o+r.dest,r.inputMove,r.write2,r.workMove2,extra,1,r.write,r.workMove,y,1,z,1⟩
  | .third => ⟨o+r.dest,r.inputMove,extra,1,r.write2,r.workMove2,r.write,r.workMove,y,1,z,1⟩

def cfg3 (M : Layout) (T s h k l m : Nat) (A B C : List Nat) : Config :=
  match M with
  | .first => cfg s h k l m 0 0 A B C (zeroTape T) (zeroTape T)
  | .second => cfg s h l m k 0 0 B C A (zeroTape T) (zeroTape T)
  | .third => cfg s h m l k 0 0 C B A (zeroTape T) (zeroTape T)

def lift (M : Layout) (o T m : Nat) (C : List Nat) (c : Config) : Config :=
  cfg3 M T (o+c.state) c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) m
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) C

theorem lift_cfg (M : Layout) (o T s h k l m : Nat) (A B C : List Nat) :
    lift M o T m C (PCMDecisionTwin.cfg T s h k l A B)=cfg3 M T (o+s) h k l m A B C := rfl

def RuleAt (P : PCMDecisionFull.Spec) (Q : PCMDecisionTwin.Spec) (M : Layout) (o : Nat) : Prop :=
  o+Q.q≤P.q ∧ ∀ s a w v x y z,s<Q.q→a<4→w<3→v<3→x<3→y<3→z<3→
    (match M with
      | .first=>P.action (o+s) a w v x y z
      | .second=>P.action (o+s) a v x w y z
      | .third=>P.action (o+s) a x v w y z)=embed M o (Q.action s a w v) x y z

theorem embed_step (P : PCMDecisionFull.Spec) (Q : PCMDecisionTwin.Spec) (M : Layout) (o : Nat) (R:RuleAt P Q M o)
    (F : ATG.PaperII.Word) (T s h k l m : Nat) (A B C : List Nat)
    (hs:s<Q.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) (hx:C.getD m 0<3) :
    step .decision (some (code P)) F (lift M o T m C (PCMDecisionTwin.cfg T s h k l A B))=
      lift M o T m C (step .decision (some (PCMDecisionTwin.code Q)) F (PCMDecisionTwin.cfg T s h k l A B)) := by
  have hs':o+s<P.q:=by have:=R.1;omega
  have ha:=inputSymbol_bound F h
  have hy:(zeroTape T).getD 0 0<3:=by simp [zeroTape]
  have hr:=R.2 s (inputSymbol F h) (A.getD k 0) (B.getD l 0) (C.getD m 0)
    ((zeroTape T).getD 0 0) ((zeroTape T).getD 0 0) hs ha hw hv hx hy hy
  rw [lift_cfg,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  cases M with
  | first=>
    change step .decision (some (code P)) F (cfg (o+s) h k l m 0 0 A B C (zeroTape T) (zeroTape T))=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hw hv hx hy hy]
    change P.action (o+s) (inputSymbol F h) (A.getD k 0) (B.getD l 0) (C.getD m 0) _ _=_ at hr
    rw [hr]
    simp [embed,cfg3,moveHead]
  | second=>
    change step .decision (some (code P)) F (cfg (o+s) h l m k 0 0 B C A (zeroTape T) (zeroTape T))=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hv hx hw hy hy]
    change P.action (o+s) (inputSymbol F h) (B.getD l 0) (C.getD m 0) (A.getD k 0) _ _=_ at hr
    rw [hr]
    simp [embed,cfg3,moveHead]
  | third=>
    change step .decision (some (code P)) F (cfg (o+s) h m l k 0 0 C B A (zeroTape T) (zeroTape T))=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hx hv hw hy hy]
    change P.action (o+s) (inputSymbol F h) (C.getD m 0) (B.getD l 0) (A.getD k 0) _ _=_ at hr
    rw [hr]
    simp [embed,cfg3,moveHead]

def run (Q : PCMDecisionTwin.Spec) (F : ATG.PaperII.Word) (c : Config) (n : Nat) :=
  iter (step .decision (some (PCMDecisionTwin.code Q)) F) c n

theorem shape (Q : PCMDecisionTwin.Spec) (F : ATG.PaperII.Word) (T s h k l : Nat) (A B : List Nat) (n : Nat)
    (hA:Good A) (hB:Good B) :
    ∃ v x k' l' A' B',run Q F (PCMDecisionTwin.cfg T s h k l A B) n=
      PCMDecisionTwin.cfg T v x k' l' A' B' ∧ Good A' ∧ Good B' := by
  induction n with
  | zero=>exact ⟨s,h,k,l,A,B,rfl,hA,hB⟩
  | succ n ih =>
    obtain ⟨v,x,k',l',A',B',he,hA',hB'⟩:=ih
    by_cases hl:v<Q.q
    · let a:=Q.action v (inputSymbol F x) (A'.getD k' 0) (B'.getD l' 0)
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=Q.legal v _ _ _ hl (inputSymbol_bound _ _) (read_good _ _ hA') (read_good _ _ hB')
      refine ⟨a.dest,moveInput F.length x a.inputMove,moveHead k' a.workMove,moveHead l' a.workMove2,
        A'.set k' a.write,B'.set l' a.write2,?_,set_good _ _ _ hA' h1,set_good _ _ _ hB' h3⟩
      change step .decision (some (PCMDecisionTwin.code Q)) F (run Q F (PCMDecisionTwin.cfg T s h k l A B) n)=_
      rw [he,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA') (read_good _ _ hB')]
    · refine ⟨v,x,k',l',A',B',?_,hA',hB'⟩
      change step .decision (some (PCMDecisionTwin.code Q)) F (run Q F (PCMDecisionTwin.cfg T s h k l A B) n)=_
      rw [he]
      exact terminal_frozen (show (PCMDecisionTwin.code Q).q≤(PCMDecisionTwin.cfg T v x k' l' A' B').state by change Q.q≤v;omega)

theorem mirror (P : PCMDecisionFull.Spec) (Q : PCMDecisionTwin.Spec) (M : Layout) (o : Nat) (R:RuleAt P Q M o)
    (F : ATG.PaperII.Word) (T s h k l m : Nat) (A B C : List Nat)
    (hA:Good A) (hB:Good B) (hC:Good C) (n : Nat)
    (pre:∀ j<n,(run Q F (PCMDecisionTwin.cfg T s h k l A B) j).state<Q.q) :
    iter (step .decision (some (code P)) F) (cfg3 M T (o+s) h k l m A B C) n=
      lift M o T m C (run Q F (PCMDecisionTwin.cfg T s h k l A B) n) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [iter,ih (fun j hj=>pre j (by omega))]
    obtain ⟨v,x,k',l',A',B',he,hA',hB'⟩:=shape Q F T s h k l A B n hA hB
    have hl:=pre n (by omega)
    rw [he] at hl
    change v<Q.q at hl
    change step .decision (some (code P)) F (lift M o T m C (run Q F (PCMDecisionTwin.cfg T s h k l A B) n))=
      lift M o T m C (step .decision (some (PCMDecisionTwin.code Q)) F (run Q F (PCMDecisionTwin.cfg T s h k l A B) n))
    rw [he]
    exact embed_step _ _ _ _ R _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA') (read_good _ _ hB') (read_good _ _ hC)

theorem until_terminal (P : PCMDecisionFull.Spec) (Q : PCMDecisionTwin.Spec) (M : Layout) (o : Nat) (R:RuleAt P Q M o)
    (F : ATG.PaperII.Word) (T s h k l m : Nat) (A B C : List Nat)
    (hA:Good A) (hB:Good B) (hC:Good C) (n : Nat)
    (term:Q.q≤(run Q F (PCMDecisionTwin.cfg T s h k l A B) n).state) :
    ∃ t,t≤n ∧ iter (step .decision (some (code P)) F) (cfg3 M T (o+s) h k l m A B C) t=
      lift M o T m C (run Q F (PCMDecisionTwin.cfg T s h k l A B) n) := by
  let c:=PCMDecisionTwin.cfg T s h k l A B
  let E:=fun j=>Q.q≤(run Q F c j).state
  have hE:∃ j,E j:=⟨n,term⟩
  let j:=Nat.find hE
  have hj:j≤n:=Nat.find_min' hE term
  have hterm:E j:=Nat.find_spec hE
  have pre:∀ i<j,(run Q F c i).state<Q.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn;omega
  have he:run Q F c n=run Q F c j:=by
    unfold run
    rw [show n=j+(n-j) by omega,iter_add]
    change iter (step .decision (some (PCMDecisionTwin.code Q)) F) (run Q F c j) (n-j)=_
    generalize n-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterm
  exact ⟨j,hj,(mirror P Q M o R F T s h k l m A B C hA hB hC j pre).trans
    (congrArg (lift M o T m C) he.symm)⟩

#print axioms embed_step
#print axioms until_terminal
end ATG.PaperII.PCMTwinEmbed
