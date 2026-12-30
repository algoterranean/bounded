import PaperIIReverseActual1069
namespace A2974
open PaperI.Native ATG.PaperII.Loader ATG.PaperII
open ATG.PaperII.ReverseActual1069 ATG.PaperII.ReverseClock1069
open ATG.PaperII.StandardNativeDecision ATG.PaperII.CanonicalRecords
open ATG.PaperII.ConventionalNativeController
open ATG.PaperII.ConventionalNativeStackSteps ATG.PaperII.ConventionalNativeInitActual ATG.PaperII.SourceModel
open ATG.PaperII.PCMCutoff (iter)
open ATG.PaperII.FairProducer PNP.TM
noncomputable section
set_option maxHeartbeats 1200000

/-- Uses actual supplied elapsed, never evaluates a nominal exponential horizon. -/
theorem reverse_first_actual {n:Nat}(M:TM n)(F:Word)(t:Nat)(yes:Bool)
    (hs:(steps M (initConfig M F) t).state=.halted (if yes then HaltState.accept else HaltState.reject)):
    ∃ j, j≤3*F.length+3+2*t ∧
      firstTerminalRows .decision (PCMDecisionFull.code (spec M)) F j
        (records (PCMDecisionFull.code (spec M)) F j) ∧
      lastState (PCMDecisionFull.code (spec M)) F j =
        (if yes then (PCMDecisionFull.code (spec M)).q else (PCMDecisionFull.code (spec M)).q+1) := by
  let A:=PCMDecisionFull.code (spec M)
  let B:=3*F.length+3+2*t
  let h:=if yes then HaltState.accept else HaltState.reject
  have hA:Legal .decision A:=PCMDecisionFull.code_legal _
  have hstate:(steps M (initConfig M F) t).state=.halted h:=hs
  obtain ⟨k,hk,he⟩:=simulate_prefix M F B t (by dsimp [B];omega)
  have hreach:(iterate (PaperI.Native.step .decision (some A) F) (initial .decision (some A) B) k).state=stopState A h:=by
    have ht:(iter (tick M F) (initial .decision (some A) B) k).state=stopState A h:=by
      rw [he]
      unfold embed
      rw [hstate]
      cases yes <;> rfl
    rw [iter_same] at ht
    exact ht
  let f:=PaperI.Native.step .decision (some A) F
  let c:=initial .decision (some A) B
  have hg:A.q≤(iterate f c k).state:=by change A.q≤(iterate _ _ _).state; rw [hreach];exact stop_ge A h
  have hend:(iterate f c B).state=stopState A h:=
    (CanonicalTimeNative.terminal_later .decision A F c k B hk hg).trans hreach
  have hstop:A.q≤(iterate f c B).state:=by rw [hend];exact stop_ge A h
  obtain ⟨j,hj⟩:=firstTerminal_exists f A.q c B hstop
  obtain ⟨hjb,hjt,hjl⟩:=(firstTerminal_exact _ _ _ _ _).mp hj
  have hjstate:(iterate f c j).state=stopState A h:=by
    rw [←CanonicalTimeNative.terminal_later .decision A F c j B hjb hjt,hend]
  have hjpos:0<j:=by
    by_contra hh
    have he:j=0:=by omega
    subst j
    change A.q≤(initial .decision (some A) B).state at hjt
    rw [legal_initial_live (serialize_exact _ _ hA)] at hjt
    have :=hA.1
    omega
  have hpad:=pad_iterate .decision A F j (B-j) j (serialize_exact _ _ hA) (Nat.le_refl _)
  rw [show j+(B-j)=B by omega] at hpad
  have hv:lastState A F j=stopState A h:=by
    rw [actual_lastState]
    exact (congrArg PaperI.Native.Config.state hpad).symm.trans hjstate
  have hsign:lastState A F j=(if yes then A.q else A.q+1):=by
    rw [hv]
    cases yes <;> rfl
  refine ⟨j,hjb,⟨(checkRows_exact _ _ _ _ _).mp (records_check A F j),hjpos,records_first_at_bound _ _ _ _ hA hjb hjl,?_⟩,hsign⟩
  change lastState A F j=A.q ∨ lastState A F j=A.q+1
  rw [hsign]
  cases yes <;> simp

theorem reverse_budget (n t d:Nat)(hd:0<d)(ht:t≤(n+2)^d):3*n+3+2*t≤(n+2)^(d+3):=by
  have hb:n+2≤(n+2)^d:=Nat.le_self_pow (by omega) _
  rw [Nat.pow_add]
  have he:8≤(n+2)^3:=by
    simpa only [show (2:Nat)^3=8 by decide] using Nat.pow_le_pow_left (by omega:2≤n+2) 3
  have hh:=Nat.mul_le_mul_left ((n+2)^d) he
  rw [Nat.mul_comm ((n+2)^d) 8] at hh
  omega

/-- The exact old packed trace/clock and sign, with one common d+3.
Only an affine horizon in actual supplied source elapsed is needed. -/
theorem reverse_actual_records {n:Nat}(M:TM n)(F challenge assignment:Word)(t d:Nat)(yes:Bool)
    (hs:(steps M (initConfig M F) t).state=.halted (if yes then HaltState.accept else HaltState.reject))
    (hd:0<d)(ht:t≤(F.length+2)^d)
    (hv:(if yes then RawParser.verify (mark F) assignment else !RawParser.verify (mark F) challenge)=true):
    let A:=PCMDecisionFull.code (spec M)
    ∃ j,0<j∧j≤3*F.length+3+2*t ∧
      checkPackedTrace .decision (markedCode .decision A) (mark F) j (traceWord A F j)=true ∧
      checkPackedClock (F.length+2) j (d+3) (clockWord (F.length+2) j (d+3))=true ∧
      firstTerminalRows .decision A F j (records A F j) ∧
      lastState A F j=(if yes then A.q else A.q+1) ∧
      (if yes then RawParser.verify (mark F) assignment else !RawParser.verify (mark F) challenge)=true := by
  dsimp only
  obtain ⟨j,hj,hfirst,hstate⟩:=reverse_first_actual M F t yes hs
  have hpos:=hfirst.2.1
  have hcap:=Nat.le_trans hj (reverse_budget F.length t d hd ht)
  exact ⟨j,hpos,hj,traceWord_valid _ _ _ (PCMDecisionFull.code_legal _),
    clockWord_valid _ _ _ (by omega) (by omega) hcap,hfirst,hstate,hv⟩

#print axioms reverse_first_actual
#print axioms reverse_budget
#print axioms reverse_actual_records
end
end A2974
