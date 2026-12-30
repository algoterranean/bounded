import Index2958
import PNP.TM.Subroutine
namespace A2958
open PNP.TM

def combineResume {A B M:Nat} (ready:Fin B→Fin A) (s:Fin B) :
    HaltState→MachineState (total A B M)
| .accept => .running (oldIndex (B:=B) (M:=M) (ready s))
| .reject => .halted .reject

def liftOld {A B M:Nat} (r:Transition A) : Transition (total A B M) :=
  ⟨Subroutine.mapState (oldIndex (B:=B) (M:=M)) MachineState.halted r.nextState,r.write,r.move⟩
def liftGrow {A B M:Nat} (ready:Fin B→Fin A) (s:Fin B) (r:Transition M) :
    Transition (total A B M) :=
  ⟨Subroutine.mapState (growIndex (A:=A) s) (combineResume ready s) r.nextState,r.write,r.move⟩

/-- Ordinary finite-control subroutine insertion with explicitly indexed
copies, not noncomputable enumeration of a large dependent product. -/
def combine {A B M:Nat} (O:TM A) (G:TM M) (haltTo:Fin A→Option (Fin B))
    (ready:Fin B→Fin A) : TM (total A B M) where
  start:=oldIndex O.start
  transition q a:=
    match decode (A:=A) (B:=B) (M:=M) q (Nat.zero_lt_of_lt G.start.isLt) with
    | .inl x=>match haltTo x with
      | none=>liftOld (B:=B) (M:=M) (O.transition x a)
      | some s=> ⟨.running (growIndex (A:=A) s G.start),a,.right⟩
    | .inr (s,j)=>liftGrow ready s (G.transition j a)

theorem combine_old {A B M:Nat} (O:TM A) (G:TM M) (exit:Fin A→Option (Fin B))
    (ready:Fin B→Fin A) (x:Fin A) (a:Symbol) (h:exit x=none) :
    (combine O G exit ready).transition (oldIndex (B:=B) (M:=M) x) a =
      liftOld (B:=B) (M:=M) (O.transition x a) := by
  simp only [combine,decode_old,h]

theorem combine_enter {A B M:Nat} (O:TM A) (G:TM M) (exit:Fin A→Option (Fin B))
    (ready:Fin B→Fin A) (x:Fin A) (a:Symbol) (s:Fin B) (h:exit x=some s) :
    (combine O G exit ready).transition (oldIndex (B:=B) (M:=M) x) a =
      ⟨.running (growIndex (A:=A) s G.start),a,.right⟩ := by
  simp only [combine,decode_old,h]

theorem combine_growth {A B M:Nat} (O:TM A) (G:TM M) (exit:Fin A→Option (Fin B))
    (ready:Fin B→Fin A) (s:Fin B) (j:Fin M) (a:Symbol) :
    (combine O G exit ready).transition (growIndex (A:=A) s j) a =
      liftGrow ready s (G.transition j a) := by
  simp only [combine,decode_grow]

theorem combine_growth_run {A B M:Nat} (O:TM A) (G:TM M) (exit:Fin A→Option (Fin B))
    (ready:Fin B→Fin A) (s:Fin B) (input output:Tape) (t:Nat)
    (h:steps G ⟨.running G.start,input⟩ t=⟨.halted .accept,output⟩) :
    ∃ k,k≤t ∧ steps (combine O G exit ready)
        ⟨.running (growIndex (A:=A) s G.start),input⟩ k=
        ⟨.running (oldIndex (B:=B) (M:=M) (ready s)),output⟩ := by
  exact Subroutine.bounded_run G (combine O G exit ready) (growIndex (A:=A) s)
    (combineResume ready s) (fun j a=>combine_growth O G exit ready s j a) input output t .accept h

#print axioms combine_old
#print axioms combine_enter
#print axioms combine_growth
#print axioms combine_growth_run
end A2958
