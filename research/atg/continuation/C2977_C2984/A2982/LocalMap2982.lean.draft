import Executable2982
namespace A2982
open PNP.TM PaperI.Native PaperI.ConventionalTrack
open PNP.Intuitionistic.SATArithmetic.BlockMachine
open A2958
set_option maxHeartbeats 300000
noncomputable def stateEquiv (q:Nat):Fin (Fintype.card (FullState q))≃Fin (StateCount q):=
  (packFull q).symm.trans (fullDigits q)

theorem stateEquiv_at {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6):
    stateEquiv q (fullState s m o c j p tag)=atState s m o c j p tag:=by
  simp [stateEquiv,fullState,atState] <;> rfl

theorem map_running {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6)(a:Symbol)(d:Direction):
    mapRow (stateEquiv q) ⟨.running (fullState s m o c j p tag),a,d⟩=
      rowRunning s m o c j p tag a d:=by simp [mapRow,mapState,rowRunning,stateEquiv_at]

theorem read_map {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(a:Symbol):
    mapRow (stateEquiv q) (liftTransition (readEmbed s o c) (readAction m j p a))=
      readLocal s m o c j p a:=by
  unfold readAction readLocal
  split
  · cases a <;> simp [liftTransition,Subroutine.mapState,readEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at]
    all_goals by_cases hj:j=0 <;> simp [liftTransition,Subroutine.mapState,readEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at,hj]
  · split <;> simp [liftTransition,Subroutine.mapState,readEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at]

theorem fwd_map {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6)(A:ForwardPlan)(a:Symbol):
    mapRow (stateEquiv q) (liftTransition (sweepEmbed s m o tag) (fwdAction A c j p a))=
      fwdLocal s m o c j p tag A a:=by
  unfold fwdAction fwdLocal
  split
  · cases a <;> simp [fwdFlagAction,liftTransition,Subroutine.mapState,sweepEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at]
    all_goals by_cases hj:j=0 <;> simp [liftTransition,Subroutine.mapState,sweepEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at,hj]
  · split <;> simp [liftTransition,Subroutine.mapState,sweepEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at]

theorem back_map {q:Nat}(s:Fin (q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6)(L:Carry)(a:Symbol):
    mapRow (stateEquiv q) (liftTransition (sweepEmbed s m o tag) (backAction L c j p a))=
      backLocal s m o c j p tag L a:=by
  unfold backAction backLocal
  split
  · simp [liftTransition,Subroutine.mapState,sweepEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at]
  · split
    · cases a <;> simp [backFlagAction,liftTransition,Subroutine.mapState,sweepEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at]
      all_goals by_cases hj:j=5 <;> simp [liftTransition,Subroutine.mapState,sweepEmbed_exact,mapRow,mapState,rowRunning,stateEquiv_at,hj]
    · rfl


#print axioms stateEquiv_at
#print axioms read_map
#print axioms fwd_map
#print axioms back_map
end A2982
