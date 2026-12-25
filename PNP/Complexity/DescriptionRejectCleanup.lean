import PNP.Complexity.InstanceRejectRight
import PNP.TM.DelimitedWorkspaceErase
import PNP.TM.CleanTransducer

/-! Complete clean output on machine-description failures after a parsed
state-count header. Right-suffix erasure is followed by delimiter-directed
left-workspace erasure and the fixed `0011` fallback writer. Early-header
failure and failures after a successful description still require their
separate left-side cleanup interfaces. -/
namespace PNP.Complexity.DescriptionRejectCleanup

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan

theorem right_output_boundary (raw : BitString) (total : Nat) (t : Tape)
    (h : DescriptionRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t) :
    DescriptionRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total (ParserRightErase.output t) := by
  obtain ⟨used, remaining, hc, segment, hr, hl⟩ := h
  refine ⟨used, remaining, hc, List.replicate t.right.length .blank ++ segment,
    (TripleMark.Route.replicate .blank (by decide) _).append hr, ?_⟩
  simp only [ParserRightErase.output, fromRight, hl, List.append_assoc]

theorem right_output_span (t : Tape) : tapeSpan (ParserRightErase.output t) = tapeSpan t := by
  simp only [ParserRightErase.output, fromRight, tapeSpan, List.length_append,
    List.length_replicate, List.length_nil]
  omega

theorem blanks_equiv (count : Nat) : ListEquiv (List.replicate count .blank) [] := by
  induction count with
  | zero => exact .refl []
  | succ count ih =>
      intro i
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem erased_equiv (count : Nat) :
    TapeEquiv (DelimitedWorkspaceErase.output count [.blank]) (initTape []) := by
  refine ⟨rfl, .refl [], ?_⟩
  change ListEquiv (List.replicate count .blank ++ [.blank]) []
  rw [← List.replicate_succ']
  exact blanks_equiv (count + 1)

def clear : TM 13 := seq ParserRightErase.machine DelimitedWorkspaceErase.machine

theorem clear_run (raw : BitString) (total : Nat) (t : Tape)
    (hl : DescriptionRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t)
    (hr : ParserRightErase.Shape t) :
    ∃ k, k ≤ 3 * tapeSpan t + 2 ∧ ∃ actual,
      steps clear ⟨.running clear.start, t⟩ k = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (initTape []) := by
  obtain ⟨a, ha, ht⟩ := ParserRightErase.run hr
  obtain ⟨b, hb, hu⟩ := DelimitedWorkspaceErase.run raw total (ParserRightErase.output t)
    (right_output_boundary raw total t hl)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs ParserRightErase.machine DelimitedWorkspaceErase.machine _ _ _ a b .accept ht hu
  refine ⟨k, ?_, _, hv, ?_⟩
  · rw [right_output_span] at hb
    unfold tapeSpan at *
    omega
  · exact erased_equiv _

def fallback : BitString := [false, false, true, true]

def writeFallback : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .blank => ⟨.running 1, .zero, .right⟩
    | 1, .blank => ⟨.running 2, .zero, .right⟩
    | 2, .blank => ⟨.running 3, .one, .right⟩
    | 3, .blank => ⟨.running 4, .one, .left⟩
    | 4, .one => ⟨.running 5, s, .left⟩
    | 5, .zero => ⟨.running 6, s, .left⟩
    | 6, .zero => ⟨.halted .accept, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem writeFallback_run : steps writeFallback (initConfig writeFallback []) 7 =
    ⟨.halted .accept, initTape fallback⟩ := by rfl

def machine : TM 20 := seq clear writeFallback

theorem run (raw : BitString) (total : Nat) (t : Tape)
    (hl : DescriptionRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t)
    (hr : ParserRightErase.Shape t) :
    ∃ k, k ≤ 3 * tapeSpan t + 9 ∧ ∃ actual,
      steps machine ⟨.running machine.start, t⟩ k = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (initTape fallback) := by
  obtain ⟨a, ha, middle, ht, he⟩ := clear_run raw total t hl hr
  obtain ⟨actual, hu, hf⟩ := run_of_tapeEquiv writeFallback he writeFallback_run
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs clear writeFallback _ _ _ a 7 .accept ht hu
  exact ⟨k, by omega, actual, hv, hf⟩

def polynomial : Polynomial := Polynomial.compose [12, 3]
  (Polynomial.add MachineDescriptionCheck.timePolynomial [0, 1])

private theorem affine_eval (p : Polynomial) (size : Nat) :
    (Polynomial.compose [12, 3] (Polynomial.add p [0, 1])).eval size =
      3 * (p.eval size + size) + 12 := by
  simp only [Polynomial.eval_compose, Polynomial.eval_add, Polynomial.eval,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  omega

theorem polynomial_eval (size : Nat) :
    polynomial.eval size = 3 * (MachineDescriptionCheck.timePolynomial.eval size + size) + 12 :=
  affine_eval MachineDescriptionCheck.timePolynomial size

/-- The description may reject for any reason after its first header parsed.
The fallback tape is clean on both sides, with an actual polynomial run. -/
theorem description_run (raw rest : BitString) (n : Nat)
    (hp : PrefixCode.parseNat raw = some (n, rest)) :
    ∃ k, k ≤ polynomial.eval raw.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        MachineDescriptionCheck.resultTape raw (InputStateBound.sourceFrame raw)⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (initTape fallback) := by
  obtain ⟨k, hk, actual, ht, he⟩ := run raw n _
    (DescriptionRejectBoundary.description_result raw rest n _ hp)
    (InstanceRejectRight.description_result raw _)
  have hs := DescriptionRejectBoundary.result_span raw
  refine ⟨k, ?_, actual, ht, he⟩
  rw [polynomial_eval]
  omega

end PNP.Complexity.DescriptionRejectCleanup
