import Online2958
namespace A2982
open PNP.TM

def mapState {a b:Nat}(f:Fin a→Fin b):MachineState a→MachineState b
| .running q=>.running (f q)
| .halted h=>.halted h

def mapRow {a b:Nat}(f:Fin a→Fin b)(r:Transition a):Transition b:=
  ⟨mapState f r.nextState,r.write,r.move⟩

def mapConfig {a b:Nat}(f:Fin a→Fin b)(c:Config a):Config b:=
  ⟨mapState f c.state,c.tape⟩

def relabel {a b:Nat}(e:Fin a≃Fin b)(M:TM a):TM b :=
  ⟨fun q s=>mapRow e (M.transition (e.symm q) s),e M.start⟩

theorem transition_exact {a b:Nat}(e:Fin a≃Fin b)(M:TM a)(q:Fin a)(sym:Symbol):
    (relabel e M).transition (e q) sym=mapRow e (M.transition q sym):=by
  simp [relabel]

theorem step_exact {a b:Nat}(e:Fin a≃Fin b)(M:TM a)(c:Config a):
    step (relabel e M) (mapConfig e c)=mapConfig e (step M c):=by
  cases hc:c.state with
  | halted h=>cases c; simp_all [step,mapConfig,mapState]
  | running q=>
    simp only [mapConfig,mapState,step,hc,transition_exact,mapRow]

theorem steps_exact {a b:Nat}(e:Fin a≃Fin b)(M:TM a)(c:Config a)(t:Nat):
    steps (relabel e M) (mapConfig e c) t=mapConfig e (steps M c t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [steps_succ,steps_succ,ih,step_exact]

theorem init_exact {a b:Nat}(e:Fin a≃Fin b)(M:TM a)(F:List Bool):
    initConfig (relabel e M) F=mapConfig e (initConfig M F):=rfl

theorem halt_exact {a b:Nat}(e:Fin a≃Fin b)(M:TM a)(F:List Bool)(t:Nat)(h:HaltState):
    (steps (relabel e M) (initConfig (relabel e M) F) t).state=.halted h ↔
    (steps M (initConfig M F) t).state=.halted h:=by
  rw [init_exact,steps_exact]
  cases he:(steps M (initConfig M F) t).state <;> simp [mapConfig,mapState,he]

#print axioms transition_exact
#print axioms step_exact
#print axioms steps_exact
#print axioms halt_exact
end A2982
