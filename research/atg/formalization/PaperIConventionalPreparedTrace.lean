import PaperIConventionalPreparedRow
import PaperIIPCMCutoff

/-! Iterate the exact physical row compiler along an actual supplied
first-terminal native trace. Total simulation time from the correctly
prepared tape is explicit. No native clock totality is assumed. -/
namespace PaperI.ConventionalTrack
open PNP.TM PaperI.Native
open ATG.PaperII.PCMCutoff (iter iter_chain)
noncomputable section
set_option maxHeartbeats 1200000

theorem source_initial_state (E:Bits) (C:Code) (hp:parseMarked .decision E=some C) (T:Nat) :
    (initial .decision (some C) T).state=0 := by
  obtain ⟨_,_,hq,_,_,_⟩:=parseMarked_exact hp
  have hh: C.rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hl:=(parseMarked_rows hp).1
    rw [he] at hl
    simp [decision_scans] at hl
    omega
  simp [initial,hh]

theorem ready_terminal (C:Code) (s:Fin (C.q+2)) (hs:C.q≤s.val) (t:Tape) :
    PNP.TM.step (fullMachine C) ⟨.running (readyState C s),t⟩ =
      ⟨.halted (if s.val=C.q then .accept else .reject),t⟩ := by
  cases t
  simp [readyState,PNP.TM.step,full_transition,fullAction,hs,Tape.read,Tape.write,applyMove]

theorem prepared_first_terminal (E F:Bits) (C:Code) (hp:parseMarked .decision E=some C)
    (t H:Nat) (cs:List PaperI.Native.Config) (h:firstTerminalRows .decision C F t cs)
    (hH:t≤H) (hF:F.length+1≤H) (left rest:List Symbol) :
    let c0:=initial .decision (some C) t
    let z:=cs.getD t c0
    steps (fullMachine C) ⟨.running (fullMachine C).start,preparedTape F c0 H left rest⟩
      (t*(48*(H+1)+12)+1) =
      ⟨.halted (if z.state=C.q then .accept else .reject),preparedTape F z H left rest⟩ := by
  dsimp only
  let c0:=initial .decision (some C) t
  let f:=PaperI.Native.step .decision (some C) F
  have hcs:cs=makeChain f c0 t:=by
    exact checkRows_unique ((checkRows_exact _ _ _ _ _).mpr h.1)
      ((checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩)
  have hrow (j:Nat) (hj:j≤t):cs.getD j c0=iter f c0 j:=by
    rw [hcs,ATG.PaperII.Loader.makeChain_getD_at _ _ _ _ _ hj,←iter_chain]
  have hinv (j:Nat) (hj:j≤t): Inv .decision (some C) F t j (iter f c0 j):=by
    induction j with
    | zero=>exact initial_inv _ _ _ _
    | succ j ih=>exact inv_step hp (ih (by omega))
  have hrun (j:Nat) (hj:j≤t): ∃ s:Fin (C.q+2),s.val=(iter f c0 j).state ∧
      steps (fullMachine C) ⟨.running (fullMachine C).start,preparedTape F c0 H left rest⟩
        (j*(48*(H+1)+12)) =
        ⟨.running (readyState C s),preparedTape F (iter f c0 j) H left rest⟩ := by
    induction j with
    | zero=>
      refine ⟨⟨0,by omega⟩,(source_initial_state E C hp t).symm,?_⟩
      simp only [Nat.zero_mul,steps,iter,readyState,fullMachine]
    | succ j ih=>
      obtain ⟨s,hs,hstep⟩:=ih (by omega)
      have ha:(iter f c0 j).state<C.q:=by rw [←hrow j (by omega)];exact h.2.2.1 j (by omega)
      obtain ⟨d,hd,hnext⟩:=native_ready_row E F C t j H (iter f c0 j) hp (hinv j (by omega)) ha
        (by omega) (by omega) hF s hs left rest
      refine ⟨d,hd,?_⟩
      rw [Nat.succ_mul,steps_add,hstep,hnext]
      rfl
  obtain ⟨s,hs,hsrun⟩:=hrun t le_rfl
  have htrow:iter f c0 t=cs.getD t (initial .decision (some C) t):=(hrow t le_rfl).symm
  have ht:C.q≤s.val:=by
    rw [hs,htrow]
    rcases h.2.2.2 with h|h <;> omega
  rw [steps_add,hsrun]
  simp only [steps]
  rw [ready_terminal _ _ ht,hs,htrow]

#print axioms source_initial_state
#print axioms ready_terminal
#print axioms prepared_first_terminal
end
end PaperI.ConventionalTrack
