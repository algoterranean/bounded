import PaperIIPCMFullClockWrapper

/-! Actual phase composition with precisely two physical work tapes,
allowing the physical roles to be swapped at phase boundaries. -/
namespace ATG.PaperII.PCMReuseTwin
open PaperI.Native PCMDecisionTwin
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
open PCMTwinEmbed (run shape)

def embed (swap : Bool) (o : Nat) (r : Action) : Action :=
  if swap then ⟨o+r.dest,r.inputMove,r.write2,r.workMove2,r.write,r.workMove⟩
  else ⟨o+r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2⟩

def cfg2 (swap : Bool) (T s h k l : Nat) (A B : List Nat) : Config :=
  if swap then cfg T s h l k B A else cfg T s h k l A B

def lift (swap : Bool) (o T : Nat) (c : Config) : Config :=
  cfg2 swap T (o+c.state) c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    (c.workCells.getD 0 []) (c.workCells.getD 1 [])

theorem lift_cfg (swap : Bool) (o T s h k l : Nat) (A B : List Nat) :
    lift swap o T (cfg T s h k l A B)=cfg2 swap T (o+s) h k l A B := rfl

def RuleAt (P Q : Spec) (swap : Bool) (o : Nat) : Prop :=
  o+Q.q≤P.q ∧ ∀ s a w v,s<Q.q→a<4→w<3→v<3→
    (if swap then P.action (o+s) a v w else P.action (o+s) a w v)=embed swap o (Q.action s a w v)

theorem embed_step (P Q : Spec) (swap : Bool) (o : Nat) (R:RuleAt P Q swap o)
    (F : ATG.PaperII.Word) (T s h k l : Nat) (A B : List Nat)
    (hs:s<Q.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .decision (some (code P)) F (lift swap o T (cfg T s h k l A B))=
      lift swap o T (step .decision (some (code Q)) F (cfg T s h k l A B)) := by
  have hs':o+s<P.q:=by have:=R.1;omega
  have hr:=R.2 s (inputSymbol F h) (A.getD k 0) (B.getD l 0) hs (inputSymbol_bound _ _) hw hv
  rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  cases swap with
  | false =>
    simp only [cfg2, Bool.false_eq_true,if_false] at *
    rw [step_live _ _ _ _ _ _ _ _ _ hs' hw hv,hr]
    simp [embed]
  | true =>
    simp only [cfg2,if_true] at *
    rw [step_live _ _ _ _ _ _ _ _ _ hs' hv hw,hr]
    simp [embed]

theorem mirror (P Q : Spec) (swap : Bool) (o : Nat) (R:RuleAt P Q swap o)
    (F : ATG.PaperII.Word) (T s h k l : Nat) (A B : List Nat)
    (hA:Good A) (hB:Good B) (n : Nat)
    (pre:∀ j<n,(run Q F (cfg T s h k l A B) j).state<Q.q) :
    iter (step .decision (some (code P)) F) (cfg2 swap T (o+s) h k l A B) n=
      lift swap o T (run Q F (cfg T s h k l A B) n) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [iter,ih (fun j hj=>pre j (by omega))]
    obtain ⟨v,x,k',l',A',B',he,hA',hB'⟩:=shape Q F T s h k l A B n hA hB
    have hl:=pre n (by omega)
    rw [he] at hl
    change v<Q.q at hl
    change step .decision (some (code P)) F (lift swap o T (run Q F (cfg T s h k l A B) n))=
      lift swap o T (step .decision (some (code Q)) F (run Q F (cfg T s h k l A B) n))
    rw [he]
    exact embed_step _ _ _ _ R _ _ _ _ _ _ _ _ hl (read_good _ _ hA') (read_good _ _ hB')

theorem until_terminal (P Q : Spec) (swap : Bool) (o : Nat) (R:RuleAt P Q swap o)
    (F : ATG.PaperII.Word) (T s h k l : Nat) (A B : List Nat)
    (hA:Good A) (hB:Good B) (n : Nat)
    (term:Q.q≤(run Q F (cfg T s h k l A B) n).state) :
    ∃ t,t≤n ∧ iter (step .decision (some (code P)) F) (cfg2 swap T (o+s) h k l A B) t=
      lift swap o T (run Q F (cfg T s h k l A B) n) := by
  let c:=cfg T s h k l A B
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
    change iter (step .decision (some (code Q)) F) (run Q F c j) (n-j)=_
    generalize n-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterm
  exact ⟨j,hj,(mirror P Q swap o R F T s h k l A B hA hB j pre).trans
    (congrArg (lift swap o T) he.symm)⟩

#print axioms embed_step
#print axioms until_terminal
end ATG.PaperII.PCMReuseTwin
