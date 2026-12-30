import Blocks2990
import ActionMap2990
import Bridge2966
import Frame2982
namespace A2990
open A2982 A2958 A2966 A2942 PNP.TM PaperI.Native PaperI.ConventionalTrack
open ATG.PaperII (Word)
open ATG.PaperII.Loader
open PaperI.ConventionalInit
noncomputable section
set_option maxHeartbeats 800000

theorem exit_conjugate (C:Code):
    radixExit C=(fun q=>nativeExit C ((stateEquiv C.q).symm q)):=by
  funext q
  generalize hq:(fullDigits C.q).symm q=z
  obtain ⟨s,m,o,c,j,p,tag⟩:=z
  have he:q=atState s m o c j p tag:=by rw [←(fullDigits C.q).apply_symm_apply q,hq];rfl
  rw [he,exit_exact]
  have hh:(stateEquiv C.q).symm (atState s m o c j p tag)=fullState s m o c j p tag:=by
    rw [←stateEquiv_at,Equiv.symm_apply_apply]
  rw [hh,nativeExit_exact]

theorem ready_conjugate (C:Code):
    radixReady C=(fun s=>stateEquiv C.q (readyState C s)):=by
  funext s
  unfold radixReady readyState
  exact (stateEquiv_at _ _ _ _ _ _ _).symm

theorem caller_conjugate (C:Code){m:Nat}(G:TM m):
    radixCaller C G=relabel (dispatchEquiv (stateEquiv C.q) (Nat.zero_lt_of_lt G.start.isLt)) (nativeCaller C G):=by
  unfold radixCaller nativeCaller
  rw [radix_machine_exact,exit_conjugate,ready_conjugate]
  exact combine_conjugate _ _ _ _ _

theorem caller_steps (C:Code){m:Nat}(G:TM m)(input:Tape)(t:Nat):
    steps (radixCaller C G) ⟨.running (radixCaller C G).start,input⟩ t=
    mapConfig (dispatchEquiv (stateEquiv C.q) (Nat.zero_lt_of_lt G.start.isLt))
      (steps (nativeCaller C G) ⟨.running (nativeCaller C G).start,input⟩ t):=by
  rw [caller_conjugate C G]
  exact steps_exact (dispatchEquiv (stateEquiv C.q) (Nat.zero_lt_of_lt G.start.isLt)) (nativeCaller C G) ⟨.running (nativeCaller C G).start,input⟩ t

/-- Exact executable fresh-input compiled code, using the actual fixed
physical initializer and growth machine. The old online proof supplies
only elapsed bound, never future budget tape. -/
theorem radix_dynamic_simulation :
    ∃ n,∃ M:TM n,∃ p:PNP.Complexity.Polynomial,∀ (F:Word)(C:Code)
      (hc:parseMarked .decision (markedCode .decision C)=some C)
      (t:Nat)(Z:List PaperI.Native.Config)(hz:firstTerminalRows .decision C F t Z),
      ∃ k,k≤p.eval F.length+initializerTime F.length 1+costSum F.length t+1 ∧
      (steps (PNP.TM.seq (PNP.TM.seq M initializer) (radixCaller C extendGrid))
        (initConfig (PNP.TM.seq (PNP.TM.seq M initializer) (radixCaller C extendGrid)) F) k).state=
        .halted (if (Z.getD t (PaperI.Native.initial .decision (some C) t)).state=C.q then .accept else .reject) := by
  obtain ⟨n,M,p,hM⟩:=constant_initialization
  refine ⟨n,M,p,?_⟩
  intro F C hc t Z hz
  obtain ⟨a,ha,mid,hr,hEq⟩:=hM F C
  obtain ⟨b,hb,hstate⟩:=online_prepared F C hc t Z hz mid hEq
  let R:=radixCaller C extendGrid
  let s:=if (Z.getD t (PaperI.Native.initial .decision (some C) t)).state=C.q then HaltState.accept else HaltState.reject
  have hrs:(steps R ⟨.running R.start,mid⟩ b).state=.halted s:=by
    change (steps (radixCaller C extendGrid) _ b).state=.halted s
    rw [caller_steps]
    change mapState _ (steps (nativeCaller C extendGrid) _ b).state=.halted s
    unfold physicalCaller at hstate
    rw [hstate]
    rfl
  let out:=(steps R ⟨.running R.start,mid⟩ b).tape
  have hfin:steps R ⟨.running R.start,mid⟩ b=⟨.halted s,out⟩:=by
    cases h:steps R ⟨.running R.start,mid⟩ b
    simp_all [out]
  obtain ⟨k,hk,hfin⟩:=seq_bounded_runs (PNP.TM.seq M initializer) R _ _ _ a b s hr hfin
  exact ⟨k,by omega,congrArg PNP.TM.Config.state hfin⟩

#print axioms exit_conjugate
#print axioms ready_conjugate
#print axioms caller_conjugate
#print axioms caller_steps
#print axioms radix_dynamic_simulation
end
end A2990
