import PNP.TM.PaddingFormat
import PNP.TM.PrependBits
import PNP.Complexity.CleanReductions
import PNP.Complexity.UniversalNP

/-! Polynomial-time padding into the canonical universal bounded-acceptance
language. The clock constructor is applied to p + 1, leaving one extra mark
for the clock terminator. Formatting and fixed-code writing both produce
fresh-input-equivalent tapes, so the reduction composes with actual deciders. -/
namespace PNP.Complexity.UniversalBoundedNP
open PNP.Strings PNP.TM PNP.Problems Tape SegmentScan

theorem paddingFormat_output_equiv (word : BitString) (clock : Nat) :
    TapeEquiv (fromRight [.blank] ((PaddingFormat.output word clock).map bitToSymbol ++ [.blank]))
      (initTape (PaddingFormat.output word clock)) := by
  generalize PaddingFormat.output word clock = bits
  cases bits with
  | nil => exact ⟨rfl, ListEquiv.blank_nil, ListEquiv.refl _⟩
  | cons b rest => exact ⟨rfl, ListEquiv.blank_nil, ListEquiv.append_blank _⟩

theorem fields_cleanPolyTime (p : Polynomial) :
    CleanPolyTimeFunction (fun input => PaddingFormat.output input (Polynomial.eval p input.length)) := by
  obtain ⟨n, M, q, hM⟩ := measureMachine_polyBounded (Polynomial.add p [1])
  refine ⟨n + 30, seq M PaddingFormat.machine,
    Polynomial.add q (Polynomial.add [18, 14, 2] (Polynomial.scalarMul 2 p)), ?_⟩
  intro input
  obtain ⟨t, ⟨a, ha, ht, _⟩, he⟩ := hM input
  have he' : TapeEquiv t (PaddingFormat.inputTape input (Polynomial.eval p input.length)) := by
    simpa only [Polynomial.eval_add, Polynomial.eval, Nat.mul_zero, Nat.add_zero,
      budgetTapeFor, PaddingFormat.inputTape, List.replicate_succ, fromRight] using he
  obtain ⟨b, hb, hu⟩ := PaddingFormat.run input (Polynomial.eval p input.length)
  obtain ⟨u, hv, hv'⟩ := run_of_tapeEquiv PaddingFormat.machine he' hu
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs M PaddingFormat.machine _ _ _ a b .accept ht hv
  refine ⟨k, ?_, u, hw, hv'.trans (paddingFormat_output_equiv input _)⟩
  simp only [Polynomial.eval_add, Polynomial.eval_scalarMul, Polynomial.eval,
    Nat.mul_zero, Nat.add_zero, Nat.mul_add, PaddingFormat.time] at hb ⊢
  have hquad : input.length * (input.length * 2) = 2 * input.length * input.length := by
    rw [Nat.mul_comm input.length 2, Nat.mul_left_comm, ← Nat.mul_assoc]
  rw [hquad]
  omega

theorem padding_eq_fields (M : EffNTM n) (p : Polynomial) (input : BitString) :
    padding M p input = encodeMachine ⟨n, M⟩ ++ PaddingFormat.output input (Polynomial.eval p input.length) := by
  simp only [padding, instanceCode, PrefixCode.prod, machineCode, PrefixCode.bits,
    PrefixCode.nat, PaddingFormat.output, List.append_assoc]

/-- A genuine polynomial-time machine, with a composable output tape. -/
theorem padding_cleanPolyTime (M : EffNTM n) (p : Polynomial) :
    CleanPolyTimeFunction (padding M p) := by
  have h := (fields_cleanPolyTime p).comp (PrependBits.cleanPolyTime (encodeMachine ⟨n, M⟩))
  have he : padding M p = (encodeMachine ⟨n, M⟩ ++ ·) ∘
      (fun input => PaddingFormat.output input (Polynomial.eval p input.length)) := by
    funext input
    exact padding_eq_fields M p input
  rw [he]
  exact h

theorem padding_polyTimeFunction (M : EffNTM n) (p : Polynomial) :
    PolyTimeFunction (padding M p) := (padding_cleanPolyTime M p).polyTimeFunction

theorem padding_polyTimeComputable (M : EffNTM n) (p : Polynomial) :
    polyTimeComputable (padding M p) :=
  cleanPolyTimeFunction_polyTimeComputable (padding_cleanPolyTime M p)

/-- The reduction witness includes actual computation, beyond the historical
preimage-closure definition of `polyTimeComputable`. -/
theorem inNP_has_polyTime_padding {L : Language} (h : inNP L) :
    ∃ n, ∃ M : EffNTM n, ∃ p : Polynomial,
      CleanPolyTimeFunction (padding M p) ∧ (∀ input, L input ↔ language (padding M p input)) := by
  obtain ⟨n, M, p, _, hM, _⟩ := inNP_has_padding h
  exact ⟨n, M, p, padding_cleanPolyTime M p, fun input => (hM input).symm⟩

theorem language_NPhard : NPhard language := by
  intro L hL
  obtain ⟨n, M, p, hf, hM⟩ := inNP_has_polyTime_padding hL
  exact ⟨padding M p, cleanPolyTimeFunction_polyTimeComputable hf, hM⟩

theorem language_NPcomplete : NPcomplete language := ⟨language_inNP, language_NPhard⟩

theorem language_inP_iff_PeqNP : inP language ↔ PeqNP := by
  constructor
  · intro h
    exact npc_in_p_implies_p_eq_np ⟨language, language_NPcomplete, h⟩
  · intro h
    exact h language language_inNP

theorem language_not_inP_iff_PneqNP : (¬ inP language) ↔ PneqNP :=
  not_congr language_inP_iff_PeqNP

end PNP.Complexity.UniversalBoundedNP
