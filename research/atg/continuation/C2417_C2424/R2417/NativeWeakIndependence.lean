import PaperIHardProperUnion
import PaperIOrdinaryPrimeStages
import PaperIIOrdinaryOldTotal1070
import PaperIISourceMCVP1070
import PaperIISourceOrdinaryTerminal1070
import PaperIIPCMIOUSActual1068

/-!
I1 of the seven-result manuscript: conditional independence of the exact
native old-language formula OrdinaryTDecFormula over each covered proper
weak stage, including the true universal bounded-matrix extension.

No standard P≠NP premise is used. The negative model is the already proved
mixed-characteristic finite-advice hull; the positive model is the actual
native PCM source. All theories and the proof relation below are the frozen
literal objects, not abstract predicates for truth or proof.
-/
namespace PaperI.Seven.NativeWeak
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.MonotoneTV0
open ATG.GuardedResourcePrograms
open PaperI.OrdinaryVerifier PaperI.HardNative PaperI.OrdinaryInterpreterTransfer
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterModularStages
open ATGPaperIIINativeOnly ATGPaperIIIModTheory ATGPaperIIICNBareNative
open ATG.PaperII
open ATG.PaperII.ActualPCMModel1070 ATG.PaperII.SourceMCVP1070
open ATG.PaperII.SourceFiniteEnv1070 ATG.PaperII.SourceV0Comprehension1070
open ATG.PaperII.SourceOldBinding1069 ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.OrdinaryOldTotal1070 ATG.PaperII.TypedNativeTotal
open ATG.PaperII.SourceModel ATG.GrammarVPVSorted
open ATG.PaperII.SourceOrdinaryTerminal1070 ATG.PaperII.SourceMarkerClosure
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
noncomputable section
set_option maxHeartbeats 1200000

/-- Implicit universal closure of all standard-true pure bounded-number
    old matrices, exactly as in the original anchored-base axioms.
    No arbitrary existential-string sentence is admitted. -/
def TrueOldBoundedAxiom (z : FullFormula) : Prop :=
  ∃ phi : Formula, z = .bounded phi ∧
    ∀ n : NEnv PaperI.NativeFormula.listModel,
      ∀ s : SEnv PaperI.NativeFormula.listModel,
        Eval PaperI.NativeFormula.listModel n s phi

def OldTruthExtension (T : Theory) : Theory :=
  fun z => T z ∨ TrueOldBoundedAxiom z

def NativeIndependent (T : Theory) : Prop :=
  ¬Provable T OrdinaryTDecFormula ∧
    ¬Provable T (.not OrdinaryTDecFormula)

theorem native_independent_of_inclusion {T U : Theory}
    (h : ProofIncl T U) (hi : NativeIndependent U) :
    NativeIndependent T :=
  ⟨fun d => hi.1 (h _ d), fun d => hi.2 (h _ d)⟩

/-- The SAME PCM native source interprets every old bounded matrix
    coordinatewise. Truth in the historical list model descends via the
    canonical-string interpretation before taking the ultrafilter class. -/
theorem old_source_true_bounded (U : Large PaperI.Native.Bits)
    (g : Nat → Routine) (cl : CNClosed U g) :
    Satisfies (oldModel U g cl) TrueOldBoundedAxiom := by
  intro z hz n s
  rcases hz with ⟨phi, rfl, hphi⟩
  change Eval (oldModel U g cl) n s phi
  apply (all_old_bounded_env U g cl phi n s).mpr
  exact U.mono (fun x _ =>
    (PaperI.PrefixStandard.std_evalI _ _ phi).mpr (hphi _ _)) U.whole

/-- The exact terminal transfer from the archived TV0 independence
    proof; reproduced locally to avoid importing its separate standard
    PneqNP equivalence path. -/
theorem actual_terminal_transfer (U : Large PaperI.Native.Bits)
    (g : Nat → Routine) (cl : CNClosed U g) (hg : Covers g) :
    TerminalTransfer U g cl := by
  intro E F d t Z W v hd hv
  exact (old_terminal_coord U g cl hg (old_satisfies_V0 U g cl) E F d hd v).mpr
    ⟨t,Z,W,hv⟩

/-- A genuine old TV0 positive model, with the full true bounded-number
    augmentation, without assuming which standard truth value P/NP has. -/
theorem pcm_tv0_true_bounded_model (pcm : PCM V FP PS H PC) :
    ∃ M : Model.{0,0},
      Satisfies M (OldTruthExtension TV0Axiom) ∧
      ∃ n : NEnv M, ∃ s : SEnv M, Holds M n s OrdinaryTDecFormula := by
  obtain ⟨P, cl, hg, ht, _⟩ := actual_pcm_model pcm
  let M := oldModel P.U P.g cl
  let n : NEnv M := fun _ => M.zero
  let s : SEnv M := fun _ => defaultCar P.U P.g cl .str
  refine ⟨M, ?_, n, s, ?_⟩
  · intro z hz n' s'
    rcases hz with hz | hz
    · exact old_satisfies_TV0 P.U P.g cl z hz n' s'
    · exact old_source_true_bounded P.U P.g cl z hz n' s'
  · exact typed_to_literal P.U P.g cl hg
      (actual_terminal_transfer P.U P.g cl hg) ht n s

/-- The precise stronger old U1 conclusion. In particular this does
    not rely on the extra standard PneqNP premise of the original
    two-sided TV0 independence statement. -/
theorem pcm_tv0_true_bounded_nonproof_neg (pcm : PCM V FP PS H PC) :
    ¬Provable (OldTruthExtension TV0Axiom) (.not OrdinaryTDecFormula) := by
  obtain ⟨M, hM, n, s, h⟩ := pcm_tv0_true_bounded_model pcm
  exact countermodel_nonproof M hM n s (fun hn => hn h)

/-- Positive-model transfer by literal proof inclusion to the old
    augmented endpoint. The negative side must be independently proved. -/
theorem pcm_weak_independence (W : Theory)
    (hweak : ¬Provable W OrdinaryTDecFormula)
    (hinc : ProofIncl W (OldTruthExtension TV0Axiom))
    (pcm : PCM V FP PS H PC) : NativeIndependent W :=
  ⟨hweak, fun hn => pcm_tv0_true_bounded_nonproof_neg pcm (hinc _ hn)⟩

/-- The full anchored proper union is a subtheory of TV0 plus true old
    bounded facts. This covers ALL positive fixed prime powers, not
    merely one modular scan. -/
theorem anchored_union_in_true_bounded_TV0 (p : Nat) (hp : 0 < p) :
    ProofIncl (anchoredProperUnion p) (OldTruthExtension TV0Axiom) := by
  apply (proofIncl_iff_models _ _).mpr
  intro M hM z hz n s
  have hTV : Satisfies M TV0Axiom := fun f hf => hM f (Or.inl hf)
  rcases hz with hbase | ⟨a,d,ha,had,rfl⟩
  · rcases hbase with hv | htrue | ⟨e,rfl⟩
    · exact hTV _ (Or.inl hv) n s
    · exact hM _ (Or.inr htrue) n s
    · exact TV0_satisfies_nativeOnly M hTV (p ^ (e+1)) (pow_pos hp _) n s
  · exact TV0_BGrant M hTV a d n s

/-- I1, strongest fixed-characteristic union, with optional true bounded
    axioms already PRESENT in the archived theory's definition. -/
theorem I1_anchored_union_PCM (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (anchoredProperUnion p) :=
  pcm_weak_independence _ (ordinary_TDec_anchored_union_nonproof p q hpq)
    (anchored_union_in_true_bounded_TV0 p (Fact.out : p.Prime).pos) pcm

theorem I1_anchored_union_IOUS (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (io : IOUS V FP H) :
    NativeIndependent (anchoredProperUnion p) :=
  I1_anchored_union_PCM p q hpq (PCMIOUSActual1068.actual_ious_implies_pcm io)

theorem I1_anchored_stage_PCM (p q a d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (ha : 0 < a) (had : a < d) (pcm : PCM V FP PS H PC) :
    NativeIndependent (anchoredStage p a d) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (anchoredStage_in_union p a d ha had) h)
    (I1_anchored_union_PCM p q hpq pcm)

theorem I1_anchored_base_PCM (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (anchoredBase p) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_anchored_union_PCM p q hpq pcm)

/-- All exact bare proper rational stages and their whole union, even
    with the verified true universal old bounded matrices. -/
theorem bare_truth_union_in_anchored (p : Nat) :
    ProofIncl (OldTruthExtension bareProperUnion) (anchoredProperUnion p) := by
  intro z h
  apply derives_mono _ h
  intro f hf
  rcases hf with (hv | hg) | ht
  · exact Or.inl (Or.inl hv)
  · exact Or.inr hg
  · exact Or.inl (Or.inr (Or.inl ht))

theorem bare_truth_stage_in_bare_truth_union (a d : Nat)
    (ha : 0 < a) (had : a < d) :
    ProofIncl (OldTruthExtension (interpreterStage a d))
      (OldTruthExtension bareProperUnion) := by
  intro z h
  apply derives_mono _ h
  intro f hf
  exact hf.elim (fun hb => Or.inl (bare_stage_subset a d ha had _ hb)) Or.inr

theorem I1_bare_union_truth_PCM (pcm : PCM V FP PS H PC) :
    NativeIndependent (OldTruthExtension bareProperUnion) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact native_independent_of_inclusion (bare_truth_union_in_anchored 2)
    (I1_anchored_union_PCM 2 3 (by decide) pcm)

theorem I1_bare_union_PCM (pcm : PCM V FP PS H PC) :
    NativeIndependent bareProperUnion :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_bare_union_truth_PCM pcm)

theorem I1_bare_stage_truth_PCM (a d : Nat) (ha : 0 < a)
    (had : a < d) (pcm : PCM V FP PS H PC) :
    NativeIndependent (OldTruthExtension (interpreterStage a d)) :=
  native_independent_of_inclusion (bare_truth_stage_in_bare_truth_union a d ha had)
    (I1_bare_union_truth_PCM pcm)

theorem I1_bare_stage_PCM (a d : Nat) (ha : 0 < a)
    (had : a < d) (pcm : PCM V FP PS H PC) :
    NativeIndependent (interpreterStage a d) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_bare_stage_truth_PCM a d ha had pcm)

theorem I1_V0_truth_PCM (pcm : PCM V FP PS H PC) :
    NativeIndependent (OldTruthExtension V0.Axiom) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => hz.elim
      (fun hv => Or.inl (Or.inl hv)) Or.inr) h)
    (I1_bare_union_truth_PCM pcm)

theorem I1_V0_PCM (pcm : PCM V FP PS H PC) : NativeIndependent V0.Axiom :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_V0_truth_PCM pcm)

/-- Add true bounded axioms to a proof inclusion when the target contains
    these matrices outright. This is proof substitution in the original
    calculus, NOT unrestricted model-elementarity. -/
theorem true_extension_to_anchored_of_inclusion (p : Nat) (T : Theory)
    (h : ProofIncl T (anchoredProperUnion p)) :
    ProofIncl (OldTruthExtension T) (anchoredProperUnion p) := by
  intro z hz
  apply derives_replace _ hz
  intro f hf
  rcases hf with ht | ht
  · exact h f (.axiomOf ht)
  · exact .axiomOf (Or.inl (Or.inr (Or.inl ht)))

theorem I1_modAnchor_truth_PCM (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (OldTruthExtension (modAnchor p)) :=
  native_independent_of_inclusion
    (true_extension_to_anchored_of_inclusion p _ (modAnchor_in_union p))
    (I1_anchored_union_PCM p q hpq pcm)

theorem I1_modLower_truth_PCM (p q a d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (OldTruthExtension (modLower p a d)) :=
  native_independent_of_inclusion
    (true_extension_to_anchored_of_inclusion p _ (fun f h =>
      modAnchor_in_union p f (anchor_contains_lower p a d f h)))
    (I1_anchored_union_PCM p q hpq pcm)

theorem I1_modUpper_truth_PCM (p q a d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (ha : 0 < a) (had : a < d)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (OldTruthExtension (modUpper p a d)) :=
  native_independent_of_inclusion
    (true_extension_to_anchored_of_inclusion p _ (modUpper_in_union p a d ha had))
    (I1_anchored_union_PCM p q hpq pcm)

theorem I1_modAnchor_PCM (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (modAnchor p) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_modAnchor_truth_PCM p q hpq pcm)

theorem I1_modLower_PCM (p q a d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (modLower p a d) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_modLower_truth_PCM p q a d hpq pcm)

theorem I1_modUpper_PCM (p q a d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (ha : 0 < a) (had : a < d) (pcm : PCM V FP PS H PC) :
    NativeIndependent (modUpper p a d) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_modUpper_truth_PCM p q a d hpq ha had pcm)

/-- The paper states the all-separately-fixed-powers lower stage. The
    archived guardedNativeGrant is the literal native scan axiom; all
    prime-power grants are treated individually, not as a common
    variable-modulus quantifier. -/
def fullPrimeLower (p a d : Nat) : Theory := fun z =>
  V0.Axiom z ∨ ∃ e : Nat, z = guardedNativeGrant a d (p ^ (e+1))

theorem fullPrimeLower_in_union (p a d : Nat) :
    ProofIncl (fullPrimeLower p a d) (anchoredProperUnion p) := by
  intro z hz
  apply derives_replace _ hz
  intro f hf
  rcases hf with hv | ⟨e,rfl⟩
  · exact .axiomOf (Or.inl (Or.inl hv))
  · let m := p ^ (e+1)
    have h : Provable (modLower m a d) (guardedNativeGrant a d m) :=
      .axiomOf (Or.inr rfl)
    have h' := anchor_contains_lower m a d _ h
    apply derives_mono _ h'
    intro k hk
    rcases hk with hv | rfl
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr (Or.inr ⟨e,rfl⟩))

theorem I1_fullPrimeLower_truth_PCM (p q a d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (OldTruthExtension (fullPrimeLower p a d)) :=
  native_independent_of_inclusion
    (true_extension_to_anchored_of_inclusion p _ (fullPrimeLower_in_union p a d))
    (I1_anchored_union_PCM p q hpq pcm)

theorem I1_fullPrimeLower_PCM (p q a d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (fullPrimeLower p a d) :=
  native_independent_of_inclusion
    (fun _ h => derives_mono (fun _ hz => Or.inl hz) h)
    (I1_fullPrimeLower_truth_PCM p q a d hpq pcm)

/-- Arbitrary individually fixed prime p: choose a different prime
    from 2 and 3, so the disjoint-characteristic theorem needs no
    additional metatheoretic premise about q. -/
theorem I1_no_extra_prime_choicePCM (p : Nat) [Fact p.Prime]
    (pcm : PCM V FP PS H PC) :
    NativeIndependent (anchoredProperUnion p) := by
  by_cases hp : p = 2
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact I1_anchored_union_PCM p 3 (by omega) pcm
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact I1_anchored_union_PCM p 2 hp pcm

/-- A single actual I1 theorem giving the strongest documented stages,
    with disjunctive PCM or IO-US premise. All weaker versions follow by
    the explicit native proof inclusion lemmas above. -/
theorem I1_all (premise : PCM V FP PS H PC ∨ IOUS V FP H) :
    NativeIndependent (OldTruthExtension V0.Axiom) ∧
    NativeIndependent (OldTruthExtension bareProperUnion) ∧
    (∀ a d, 0 < a → a < d →
      NativeIndependent (OldTruthExtension (interpreterStage a d))) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      NativeIndependent (anchoredProperUnion p) ∧
      NativeIndependent (anchoredBase p) ∧
      NativeIndependent (OldTruthExtension (modAnchor p)) ∧
      (∀ a d, NativeIndependent (OldTruthExtension (modLower p a d)) ∧
        NativeIndependent (OldTruthExtension (fullPrimeLower p a d))) ∧
      (∀ a d, 0 < a → a < d →
        NativeIndependent (OldTruthExtension (modUpper p a d)) ∧
        NativeIndependent (anchoredStage p a d))) := by
  have pcm : PCM V FP PS H PC := premise.elim id PCMIOUSActual1068.actual_ious_implies_pcm
  refine ⟨I1_V0_truth_PCM pcm, I1_bare_union_truth_PCM pcm,
    fun a d ha had => I1_bare_stage_truth_PCM a d ha had pcm, ?_⟩
  intro p q _ _ hpq
  refine ⟨I1_anchored_union_PCM p q hpq pcm, I1_anchored_base_PCM p q hpq pcm,
    I1_modAnchor_truth_PCM p q hpq pcm, fun a d =>
      ⟨I1_modLower_truth_PCM p q a d hpq pcm,
        I1_fullPrimeLower_truth_PCM p q a d hpq pcm⟩, ?_⟩
  exact fun a d ha had => ⟨I1_modUpper_truth_PCM p q a d hpq ha had pcm,
    I1_anchored_stage_PCM p q a d hpq ha had pcm⟩

#print axioms old_source_true_bounded
#print axioms pcm_tv0_true_bounded_model
#print axioms pcm_tv0_true_bounded_nonproof_neg
#print axioms I1_anchored_union_PCM
#print axioms I1_bare_union_truth_PCM
#print axioms I1_modLower_truth_PCM
#print axioms I1_modUpper_truth_PCM
#print axioms I1_fullPrimeLower_truth_PCM
#print axioms I1_no_extra_prime_choicePCM
#print axioms I1_all

end
end PaperI.Seven.NativeWeak
