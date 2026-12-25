import PNP.Complexity.DescriptionRejectCleanup
import PNP.TM.GuardedWorkspaceErase

/-! Clean accepting `0011` on every malformed instance with a terminated
first header, including all later input and clock failures. The machine
combines right erasure, the zero-guarded left eraser and a constant writer. -/
namespace PNP.Intuitionistic.SATArithmetic.InstanceRejectCleanup

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.Complexity

theorem right_output_boundary (raw : BitString) (total : Nat) (t : Tape)
    (h : InstanceRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t) :
    InstanceRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total (ParserRightErase.output t) := by
  obtain ⟨used, remaining, hc, segment, hr, hl⟩ := h
  refine ⟨used, remaining, hc, List.replicate t.right.length .blank ++ segment,
    (GuardedTriple.replicate_route .blank (by decide) _).append hr, ?_⟩
  simp only [ParserRightErase.output, fromRight, hl, List.append_assoc]

def clear : TM 14 := seq ParserRightErase.machine GuardedWorkspaceErase.machine

theorem clear_run (raw : BitString) (total : Nat) (t : Tape)
    (hl : InstanceRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t)
    (hr : ParserRightErase.Shape t) :
    ∃ k, k ≤ 3 * tapeSpan t + 2 ∧ ∃ actual,
      steps clear ⟨.running clear.start, t⟩ k = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (initTape []) := by
  obtain ⟨a, ha, ht⟩ := ParserRightErase.run hr
  obtain ⟨b, hb, hu⟩ := GuardedWorkspaceErase.run raw total (ParserRightErase.output t)
    (right_output_boundary raw total t hl)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs ParserRightErase.machine GuardedWorkspaceErase.machine _ _ _ a b .accept ht hu
  refine ⟨k, ?_, _, hv, DescriptionRejectCleanup.erased_equiv _⟩
  rw [DescriptionRejectCleanup.right_output_span] at hb
  unfold tapeSpan at *
  omega

def machine : TM 21 := seq clear DescriptionRejectCleanup.writeFallback

theorem run (raw : BitString) (total : Nat) (t : Tape)
    (hl : InstanceRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t)
    (hr : ParserRightErase.Shape t) :
    ∃ k, k ≤ 3 * tapeSpan t + 9 ∧ ∃ actual,
      steps machine ⟨.running machine.start, t⟩ k = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (initTape DescriptionRejectCleanup.fallback) := by
  obtain ⟨a, ha, middle, ht, he⟩ := clear_run raw total t hl hr
  obtain ⟨actual, hu, hf⟩ := run_of_tapeEquiv DescriptionRejectCleanup.writeFallback he
    DescriptionRejectCleanup.writeFallback_run
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs clear DescriptionRejectCleanup.writeFallback _ _ _ a 7 .accept ht hu
  exact ⟨k, by omega, actual, hv, hf⟩

def polynomial : Polynomial := Polynomial.compose [12, 3]
  (Polynomial.add InstanceSyntax.timePolynomial [0, 1])

private theorem affine_eval (p : Polynomial) (size : Nat) :
    (Polynomial.compose [12, 3] (Polynomial.add p [0, 1])).eval size =
      3 * (p.eval size + size) + 12 := by
  simp only [Polynomial.eval_compose, Polynomial.eval_add, Polynomial.eval,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  omega

theorem polynomial_eval (size : Nat) :
    polynomial.eval size = 3 * (InstanceSyntax.timePolynomial.eval size + size) + 12 :=
  affine_eval InstanceSyntax.timePolynomial size

theorem instance_run (raw rest : BitString) (n : Nat)
    (hp : PrefixCode.parseNat raw = some (n, rest)) (hbad : InstanceSyntax.parse raw = none) :
    ∃ k, k ≤ polynomial.eval raw.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (initTape DescriptionRejectCleanup.fallback) := by
  obtain ⟨total, hl⟩ := InstanceRejectBoundary.instance_reject raw rest n _ hp hbad
  obtain ⟨k, hk, actual, ht, he⟩ := run raw total _ hl (InstanceRejectRight.instance_reject raw _ hbad)
  have hs := InstanceRejectRight.result_span raw
  refine ⟨k, ?_, actual, ht, he⟩
  rw [polynomial_eval]
  omega

end PNP.Intuitionistic.SATArithmetic.InstanceRejectCleanup
