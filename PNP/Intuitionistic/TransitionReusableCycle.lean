import PNP.Intuitionistic.TransitionDecodedCycle
import PNP.TM.TransitionMetadataCleanup

/-! A complete selected-transition invocation, including recovery of both
metadata banks and return to the first master bit. Its seven context registers
survive, the output reservation loses exactly the generated bits, and the
master-side gap grows by exactly the decoded state value. Finding the selected
field and validating/enumerating the raw table are separate obligations. -/

namespace PNP.Intuitionistic.SATArithmetic.TransitionReusableCycle

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity TransitionPositionSource

def machine : TM 10041 := seq TransitionDecodedCycle.machine TransitionMetadataCleanup.machine
def freed (r : Registers) := TransitionMetadataCleanup.freed r.nextState r.writeSymbol r.direction.val
def runtime (r : Registers) (before after : BitString) (gap written : Nat) :=
  TransitionDecodedCycle.runtime r before after gap written +
  TransitionMetadataCleanup.runtime r.nextState r.writeSymbol r.direction.val
    (TransitionDecodedCycle.master r before after) gap (TransitionDecodedCycle.context r)
    (written+(TransitionRegisterCycle.bits r).length)

def masterTape (r : Registers) (before after word : BitString) (gap capacity : Nat) (right : List Symbol) : Tape :=
  SegmentScan.fromRight [.mark]
    ((TransitionDecodedCycle.master r before after).map bitToSymbol ++ List.replicate gap .blank ++
      .mark :: UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity right)

theorem run_exact (r : Registers) (before after word : BitString) (gap spare : Nat) (right : List Symbol)
    (hw : r.writeSymbol < 4) :
    ∃ k, k ≤ runtime r before after gap word.length ∧
      steps machine ⟨.running machine.start,
        TransitionDecodedCycle.inputTape r before after word gap (TransitionDecodedCycle.space r+spare+1) right⟩ k =
        ⟨.halted .accept,
          TransitionMetadataCleanup.outputTape (TransitionDecodedCycle.master r before after)
            (gap+freed r+1) (TransitionDecodedCycle.context r) (word ++ TransitionRegisterCycle.bits r)
            (TransitionDecodedCycle.space r+spare+1-(TransitionRegisterCycle.bits r).length) [] right⟩ := by
  obtain ⟨a,ha,ht⟩ := TransitionDecodedCycle.run r before after word gap spare right hw
  have hb0 := TransitionRegisterCycle.bits_le_space r
  have hb : (TransitionRegisterCycle.bits r).length ≤ TransitionRegisterCycle.space r := by
    dsimp [TransitionRegisterCycle.space]; omega
  let remaining := TransitionRegisterCycle.space r+spare-(TransitionRegisterCycle.bits r).length
  have hcap : TransitionRegisterCycle.space r+spare+1-(TransitionRegisterCycle.bits r).length = remaining+1 := by
    dsimp [remaining]; omega
  rw [hcap,← TransitionDecodedCycle.context_fields] at ht
  obtain ⟨b,hbb,hu⟩ := TransitionMetadataCleanup.run r.nextState r.writeSymbol r.direction.val
    (TransitionDecodedCycle.master r before after) gap (TransitionDecodedCycle.context r)
    (word ++ TransitionRegisterCycle.bits r) remaining [] right rfl
  have hfinal : remaining+TransitionMetadataCleanup.freed r.nextState r.writeSymbol r.direction.val+1 =
      TransitionDecodedCycle.space r+spare+1-(TransitionRegisterCycle.bits r).length := by
    dsimp [remaining,TransitionMetadataCleanup.freed,TransitionDecodedCycle.space]; omega
  rw [hfinal] at hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionDecodedCycle.machine TransitionMetadataCleanup.machine
    _ _ _ a b .accept ht hu
  simp only [List.length_append] at hbb
  exact ⟨k,by simp only [runtime]; omega,hr⟩

theorem run_capacity (r : Registers) (before after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hw : r.writeSymbol < 4) (hcap : TransitionDecodedCycle.space r+1 ≤ capacity) :
    ∃ k, k ≤ runtime r before after gap word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionDecodedCycle.inputTape r before after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (masterTape r before after (word ++ TransitionRegisterCycle.bits r)
        (gap+freed r+1) (capacity-(TransitionRegisterCycle.bits r).length) right) := by
  have he : TransitionDecodedCycle.space r+(capacity-TransitionDecodedCycle.space r-1)+1=capacity := by omega
  obtain ⟨k,hk,ht⟩ := run_exact r before after word gap (capacity-TransitionDecodedCycle.space r-1) right hw
  rw [he] at ht
  exact ⟨k,hk,_,ht,TransitionMetadataCleanup.output_equiv _ _ _ _ _ _⟩

/-- Only the newly generated bits permanently consume output capacity. -/
theorem run (r : Registers) (before after word : BitString) (gap spare : Nat) (right : List Symbol)
    (hw : r.writeSymbol < 4) :
    ∃ k, k ≤ runtime r before after gap word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        TransitionDecodedCycle.inputTape r before after word gap (TransitionDecodedCycle.space r+spare+1) right⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (masterTape r before after (word ++ TransitionRegisterCycle.bits r)
        (gap+freed r+1) (TransitionDecodedCycle.space r+spare+1-(TransitionRegisterCycle.bits r).length) right) :=
  run_capacity r before after word gap _ right hw (by omega)

theorem gap_conservation (r : Registers) (gap : Nat) (hw : r.writeSymbol < 4) :
    gap+freed r+1 = TransitionMetadata.space (TransitionMetadata.residue (TransitionDecodedCycle.code r))+gap+1+r.nextState := by
  obtain ⟨_,hs,hd⟩ := TransitionDecodedCycle.metadata r hw
  simp only [TransitionMetadata.space,TransitionMetadata.residue,freed,TransitionMetadataCleanup.freed]
  rw [hs,hd]
  omega

/-- When the selected field is first, the restored master cursor is already
the next invocation's cursor, with a precisely updated blank reservation. -/
theorem first_cursor (r : Registers) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hw : r.writeSymbol < 4) :
    masterTape r [] after word (gap+freed r+1) capacity right =
      TransitionDecodedCycle.inputTape r [] after word (gap+r.nextState) capacity right := by
  rw [gap_conservation r gap hw]
  simp only [masterTape,TransitionDecodedCycle.inputTape,TransitionDecodedCycle.master,TransitionMetadata.master,
    TransitionMetadata.inputTape,RetainedStart.copyTape,List.map_nil,List.reverse_nil,List.nil_append,
    List.replicate_zero,List.map_append,List.map_replicate,List.map_cons,bitToSymbol,
    List.append_assoc,List.cons_append]
  have he : TransitionMetadata.space (TransitionMetadata.residue (TransitionDecodedCycle.code r))+gap+1+r.nextState =
      TransitionMetadata.space (TransitionMetadata.residue (TransitionDecodedCycle.code r))+(gap+r.nextState)+1 := by omega
  rw [he]

/-- Two actual invocations compose despite the explicit exterior blanks left
by cleanup. This is a fixed two-call test of the reusable interface, not the
still-missing tape-controlled enumeration of different transition fields. -/
theorem twice_run (r : Registers) (after word : BitString) (gap spare : Nat) (right : List Symbol)
    (hw : r.writeSymbol < 4) :
    ∃ k, k ≤ runtime r [] after gap word.length +
        runtime r [] after (gap+r.nextState) (word.length+(TransitionRegisterCycle.bits r).length) ∧ ∃ actual,
      steps (seq machine machine) ⟨.running (seq machine machine).start,
        TransitionDecodedCycle.inputTape r [] after word gap
          (TransitionDecodedCycle.space r+spare+(TransitionRegisterCycle.bits r).length+1) right⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (masterTape r [] after (word ++ TransitionRegisterCycle.bits r ++ TransitionRegisterCycle.bits r)
        (gap+r.nextState+freed r+1)
        (TransitionDecodedCycle.space r+spare+1-(TransitionRegisterCycle.bits r).length) right) := by
  obtain ⟨a,ha,first,ht,he⟩ := run_capacity r [] after word gap
    (TransitionDecodedCycle.space r+spare+(TransitionRegisterCycle.bits r).length+1) right hw (by omega)
  have hcap : TransitionDecodedCycle.space r+spare+(TransitionRegisterCycle.bits r).length+1-
      (TransitionRegisterCycle.bits r).length = TransitionDecodedCycle.space r+spare+1 := by omega
  rw [hcap,first_cursor r after (word ++ TransitionRegisterCycle.bits r) gap _ right hw] at he
  obtain ⟨b,hb,second,hu,hf⟩ := run r [] after (word ++ TransitionRegisterCycle.bits r) (gap+r.nextState) spare right hw
  obtain ⟨actual,hv,hg⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs machine machine _ _ _ a b .accept ht hv
  simp only [List.length_append] at hb
  exact ⟨k,by omega,actual,hr,hg.trans hf⟩

def polynomial : Polynomial := Polynomial.add TransitionDecodedCycle.polynomial
  (Polynomial.compose TransitionMetadataCleanup.polynomial [37,118])

theorem bounds (r : Registers) (before after : BitString) (gap written n : Nat)
    (h : (fields r).sum+10+(TransitionDecodedCycle.master r before after).length+gap+written ≤ n) :
    runtime r before after gap written ≤ polynomial.eval n ∧
      TransitionDecodedCycle.space r ≤ TransitionDecodedCycle.spacePolynomial.eval n ∧ gap+freed r+1 ≤ n+4 := by
  obtain ⟨hd,hs⟩ := TransitionDecodedCycle.bounds r before after gap written n h
  have hfields : (fields r).sum = (TransitionDecodedCycle.context r).sum+r.nextState+r.writeSymbol+r.direction.val := by
    rw [← TransitionDecodedCycle.context_fields]
    simp only [List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have hb := TransitionPreparedSource.bits_length_le (sourceRegisters r)
  change (TransitionRegisterCycle.bits r).length ≤ 9*(TransitionSourceBank.sources r).sum+28 at hb
  have hsum := TransitionSourceBank.sources_sum_le r
  have hbits : (TransitionRegisterCycle.bits r).length ≤ 117*(fields r).sum+37 := by omega
  have hc := TransitionMetadataCleanup.runtime_le r.nextState r.writeSymbol r.direction.val
    (TransitionDecodedCycle.master r before after) gap (TransitionDecodedCycle.context r)
    (written+(TransitionRegisterCycle.bits r).length) (118*n+37) (by omega)
  refine ⟨?_,hs,?_⟩
  · simp only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval_compose]
    have he : Polynomial.eval [37,118] n = 118*n+37 := by simp [Polynomial.eval,Nat.mul_comm,Nat.add_comm]
    rw [he]
    omega
  · dsimp [freed,TransitionMetadataCleanup.freed]
    omega

end PNP.Intuitionistic.SATArithmetic.TransitionReusableCycle
