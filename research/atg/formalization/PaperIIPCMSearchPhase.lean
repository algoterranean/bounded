import PaperIIPCMOutputSkip
import PaperIIPCMBufferedWrapper

/-! Actual native two-physical-work-tape search phase composition.
A phase may exchange the roles of its two physical tapes. The existing
append-only output is preserved and genuine append actions match.
The transfer stops at the actual earliest terminal of the source
phase, not an enlarged phase clock. -/
namespace ATG.PaperII.PCMSearchPhase
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)

def embed (swap : Bool) (o : Nat) (r : Action) : Action :=
  if swap then ⟨o+r.dest,r.inputMove,r.write2,r.workMove2,r.write,r.workMove,r.out⟩
  else ⟨o+r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,r.out⟩

def cfg2 (swap : Bool) (T s h k l : Nat) (A B : List Nat) (out : Word) : Config :=
  if swap then cfg T s h l k B A out else cfg T s h k l A B out

def lift (swap : Bool) (o T : Nat) (c : Config) : Config :=
  cfg2 swap T (o+c.state) c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) c.output

theorem lift_cfg (swap : Bool) (o T s h k l : Nat) (A B : List Nat) (out : Word) :
    lift swap o T (cfg T s h k l A B out)=cfg2 swap T (o+s) h k l A B out := rfl

def RuleAt (P Q : Spec) (swap : Bool) (o : Nat) : Prop :=
  o+Q.q≤P.q ∧ ∀ s a w v,s<Q.q→a<4→w<3→v<3→
    (if swap then P.action (o+s) a v w else P.action (o+s) a w v)=embed swap o (Q.action s a w v)

theorem embed_step (P Q : Spec) (swap : Bool) (o : Nat) (R:RuleAt P Q swap o)
    (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<Q.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .search (some (code P)) F (lift swap o T (cfg T s h k l A B out))=
      lift swap o T (step .search (some (code Q)) F (cfg T s h k l A B out)) := by
  have hs':o+s<P.q:=by have:=R.1;omega
  have hr:=R.2 s (inputSymbol F h) (A.getD k 0) (B.getD l 0) hs (inputSymbol_bound _ _) hw hv
  rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  cases swap with
  | false =>
    simp only [cfg2,Bool.false_eq_true,if_false] at *
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs' hw hv,hr]
    simp [embed]
  | true =>
    simp only [cfg2,if_true] at *
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs' hv hw,hr]
    simp [embed]

def run (P : Spec) (F : Word) (c : Config) (n : Nat) : Config :=
  iter (step .search (some (code P)) F) c n

theorem shape (Q : Spec) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word) (n : Nat)
    (hA:Good A) (hB:Good B) :
    ∃ v x k' l' A' B' out',run Q F (cfg T s h k l A B out) n=
      cfg T v x k' l' A' B' out' ∧ Good A' ∧ Good B' := by
  induction n with
  | zero=>exact ⟨s,h,k,l,A,B,out,rfl,hA,hB⟩
  | succ n ih =>
    obtain ⟨v,x,k',l',A',B',out',he,hA',hB'⟩:=ih
    by_cases hl:v<Q.q
    · let a:=Q.action v (inputSymbol F x) (A'.getD k' 0) (B'.getD l' 0)
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=Q.legal v _ _ _ hl (inputSymbol_bound _ _) (read_good _ _ hA') (read_good _ _ hB')
      refine ⟨a.dest,moveInput F.length x a.inputMove,moveHead k' a.workMove,moveHead l' a.workMove2,
        A'.set k' a.write,B'.set l' a.write2,out'++appendAction .search a.out,?_,set_good _ _ _ hA' h1,set_good _ _ _ hB' h3⟩
      change step .search (some (code Q)) F (run Q F (cfg T s h k l A B out) n)=_
      rw [he,step_live _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA') (read_good _ _ hB')]
    · refine ⟨v,x,k',l',A',B',out',?_,hA',hB'⟩
      change step .search (some (code Q)) F (run Q F (cfg T s h k l A B out) n)=_
      rw [he]
      exact terminal_frozen (show (code Q).q≤(cfg T v x k' l' A' B' out').state by change Q.q≤v;omega)

theorem mirror (P Q : Spec) (swap : Bool) (o : Nat) (R:RuleAt P Q swap o)
    (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hA:Good A) (hB:Good B) (n : Nat)
    (pre:∀ j<n,(run Q F (cfg T s h k l A B out) j).state<Q.q) :
    iter (step .search (some (code P)) F) (cfg2 swap T (o+s) h k l A B out) n=
      lift swap o T (run Q F (cfg T s h k l A B out) n) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [iter,ih (fun j hj=>pre j (by omega))]
    obtain ⟨v,x,k',l',A',B',out',he,hA',hB'⟩:=shape Q F T s h k l A B out n hA hB
    have hl:=pre n (by omega)
    rw [he] at hl
    change v<Q.q at hl
    change step .search (some (code P)) F (lift swap o T (run Q F (cfg T s h k l A B out) n))=
      lift swap o T (step .search (some (code Q)) F (run Q F (cfg T s h k l A B out) n))
    rw [he]
    exact embed_step _ _ _ _ R _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA') (read_good _ _ hB')

theorem until_terminal (P Q : Spec) (swap : Bool) (o : Nat) (R:RuleAt P Q swap o)
    (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hA:Good A) (hB:Good B) (n : Nat)
    (term:Q.q≤(run Q F (cfg T s h k l A B out) n).state) :
    ∃ t,t≤n ∧ iter (step .search (some (code P)) F) (cfg2 swap T (o+s) h k l A B out) t=
      lift swap o T (run Q F (cfg T s h k l A B out) n) := by
  let c:=cfg T s h k l A B out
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
    change iter (step .search (some (code Q)) F) (run Q F c j) (n-j)=_
    generalize n-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterm
  exact ⟨j,hj,(mirror P Q swap o R F T s h k l A B out hA hB j pre).trans
    (congrArg (lift swap o T) he.symm)⟩

#print axioms embed_step
#print axioms until_terminal
end ATG.PaperII.PCMSearchPhase
