import PNP.Intuitionistic.ParsedSATWriter
import PNP.Intuitionistic.InstanceRejectCleanup
import PNP.Intuitionistic.SATReduction
import PNP.TM.HeaderGate
import PNP.TM.OnReject

/-! The total clean polynomial-time reduction, including every malformed
binary source word. A preserving header gate separates early failure from
the guarded parser workspace; both failure branches accept clean `0011`.
The final theorems remove the runtime premise from the conditional
independence and consistency endpoints for the frozen constructive sentence. -/
namespace PNP.Intuitionistic.SATArithmetic.TotalSATReduction

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity

def checked := OnReject.machine ParsedSATWriter.machine InstanceRejectCleanup.machine
def gated := seq HeaderGate.machine checked
def early := seq HeaderGate.clearInput DescriptionRejectCleanup.writeFallback
def machine := OnReject.machine gated early

def polynomial : Polynomial := Polynomial.add
  (Polynomial.add ParsedSATWriter.polynomial InstanceRejectCleanup.polynomial) [10, 3]

private theorem sum_eval (p q : Polynomial) (size : Nat) :
    (Polynomial.add (Polynomial.add p q) [10, 3]).eval size =
      p.eval size + q.eval size + 3 * size + 10 := by
  rw [Polynomial.eval_add, Polynomial.eval_add]
  simp only [Polynomial.eval, Nat.mul_zero, Nat.add_zero]
  omega

theorem polynomial_eval (size : Nat) : polynomial.eval size =
    ParsedSATWriter.polynomial.eval size + InstanceRejectCleanup.polynomial.eval size + 3 * size + 10 :=
  sum_eval ParsedSATWriter.polynomial InstanceRejectCleanup.polynomial size

theorem reduce_reject (raw : BitString) (hbad : InstanceSyntax.parse raw = none) :
    BoundedSAT.reduce raw = DescriptionRejectCleanup.fallback := by
  unfold BoundedSAT.reduce
  split
  next n M input clock hp =>
    have ht := (InstanceSyntax.parse_spec raw (⟨n, M⟩, input, clock)).mpr hp
    rw [hbad] at ht
    contradiction
  next => rfl

theorem early_run (raw : BitString) :
    ∃ k, k ≤ raw.length + 8 ∧ ∃ actual,
      steps early (initConfig early raw) k = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (initTape DescriptionRejectCleanup.fallback) := by
  obtain ⟨middle, ht, he⟩ := HeaderGate.clear_run raw
  obtain ⟨actual, hu, hf⟩ := run_of_tapeEquiv DescriptionRejectCleanup.writeFallback he
    DescriptionRejectCleanup.writeFallback_run
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs HeaderGate.clearInput DescriptionRejectCleanup.writeFallback _ _ _
    (raw.length + 1) 7 .accept ht hu
  exact ⟨k, by omega, actual, hv, hf⟩

theorem checked_run (raw rest : BitString) (count : Nat)
    (hp : PrefixCode.parseNat raw = some (count, rest)) :
    ∃ k, k ≤ ParsedSATWriter.polynomial.eval raw.length + InstanceRejectCleanup.polynomial.eval raw.length ∧
      ∃ actual, steps checked (initConfig checked raw) k = ⟨.halted .accept, actual⟩ ∧
        TapeEquiv actual (initTape (BoundedSAT.reduce raw)) := by
  cases he : InstanceSyntax.parse raw with
  | none =>
      obtain ⟨a, ha, ht⟩ := ParsedSATWriter.reject_run raw he
      obtain ⟨b, hb, actual, hu, hf⟩ := InstanceRejectCleanup.instance_run raw rest count hp he
      obtain ⟨k, hk, hv⟩ := OnReject.reject ParsedSATWriter.machine InstanceRejectCleanup.machine _ _ _ a b ht hu
      exact ⟨k, by omega, actual, hv, by simpa only [reduce_reject raw he] using hf⟩
  | some value =>
      obtain ⟨a, ha, actual, ht, hf⟩ := ParsedSATWriter.computes_on_parsed raw (by rw [he]; rfl)
      obtain ⟨k, hk, hv⟩ := OnReject.accept ParsedSATWriter.machine InstanceRejectCleanup.machine _ _ a ht
      exact ⟨k, by omega, actual, hv, hf⟩

/-- One fixed machine accepts the exact frozen output on every binary word,
and its entire output tape is equivalent to a fresh input tape. -/
theorem run (raw : BitString) :
    CleanOutputsWithin machine raw (BoundedSAT.reduce raw) (polynomial.eval raw.length) := by
  cases hp : PrefixCode.parseNat raw with
  | none =>
      have hbad : InstanceSyntax.parse raw = none := by
        simp [InstanceSyntax.parse, UniversalBoundedNP.parseMachine, hp]
      obtain ⟨a, ha, middle, ht, he⟩ := HeaderGate.reject_run raw hp
      obtain ⟨b, hb, hu⟩ := seq_bounded_reject HeaderGate.machine checked _ _ a ht
      obtain ⟨c, hc, expected, hv, hf⟩ := early_run raw
      obtain ⟨actual, hw, hg⟩ := run_of_tapeEquiv early he hv
      obtain ⟨k, hk, hz⟩ := OnReject.reject gated early _ _ _ b c hu hw
      refine ⟨k, ?_, actual, hz, ?_⟩
      · rw [polynomial_eval]; omega
      · simpa only [reduce_reject raw hbad] using hg.trans hf
  | some parsed =>
      obtain ⟨count, rest⟩ := parsed
      obtain ⟨a, ha, middle, ht, he⟩ := HeaderGate.accept_run raw rest count hp
      obtain ⟨b, hb, expected, hu, hf⟩ := checked_run raw rest count hp
      obtain ⟨actual, hv, hg⟩ := run_of_tapeEquiv checked he hu
      obtain ⟨c, hc, hw⟩ := seq_bounded_runs HeaderGate.machine checked _ _ _ a b .accept ht hv
      obtain ⟨k, hk, hz⟩ := OnReject.accept gated early _ _ c hw
      exact ⟨k, by rw [polynomial_eval]; omega, actual, hz, hg.trans hf⟩

theorem clean_polynomial_time : CleanPolyTimeFunction BoundedSAT.reduce :=
  ⟨_, machine, polynomial, run⟩

/-- Every NP language has a reduction witnessed by an actual clean
polynomial-time machine, beyond the historical preimage-closure interface. -/
theorem inNP_has_clean_reduction {L : PNP.Problems.Language} (hL : inNP L) :
    ∃ f, CleanPolyTimeFunction f ∧ ∀ raw, L raw ↔ MachineComplexity.language (f raw) := by
  obtain ⟨n, M, p, hf, hM⟩ := UniversalBoundedNP.inNP_has_polyTime_padding hL
  refine ⟨BoundedSAT.reduce ∘ UniversalBoundedNP.padding M p, hf.comp clean_polynomial_time, ?_⟩
  intro raw
  exact (hM raw).trans (BoundedSAT.reduce_correct _).symm

theorem SAT_NPcomplete : NPcomplete MachineComplexity.language :=
  SATReduction.NPcomplete_of_reduction_runtime clean_polynomial_time

theorem truth_iff_PneqNP (ρ : NEnv) : sentence.truth ρ ↔ PneqNP :=
  SATReduction.truth_iff_PneqNP_of_reduction_runtime clean_polynomial_time ρ

theorem conditional_independence (hp : PneqNP) :
    (¬ IS12 [] sentence) ∧ (¬ IS12 [] sentence.neg) :=
  SATReduction.independence_of_reduction_runtime clean_polynomial_time hp

theorem conditional_consistency (hp : PneqNP) :
    (¬ IS12 [sentence] Formula.bot) ∧ (¬ IS12 [sentence.neg] Formula.bot) :=
  SATReduction.consistency_of_reduction_runtime clean_polynomial_time hp

end PNP.Intuitionistic.SATArithmetic.TotalSATReduction
