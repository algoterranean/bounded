import PaperIIINativeLargeHistory
import PaperIIINativeArbitraryPrefixScale
import PaperIIINativeCeiling
import PaperIIIInterpreterEndpoint

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIIGenericScanGrant ATGPaperIIIGenericScanHost
open ATGPaperIIINativeCeiling ATGPaperIIINativeArbitraryPrefixScale
open ATGPaperIIINativeLargeHostProjection ATGPaperIIINativeStaticChecker
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterCode
open ATG.GuardedResourcePrograms
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

/-- Same rational B stage computes the genuine native history of every fixed
    legal code, even when the actual full input dwarfs the elapsed prefix.
    Evaluate at most a T-bit marked prefix; exactly reproject typed state,
    work, output and input-head flags to the actual larger host layout. -/
theorem B_native_valid_any_length (M : Model) (HV : Satisfies M V0.Axiom)
    (p a : Nat) (hp : 0<p)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (E0 : Bits) (hC : parseMarked .search E0=some C)
    (E F : M.Str) (hE : FixedBits M E E0) (hLen : M.length E=nv M E0.length)
    (n T x hr hx : M.Num) (ss : SEnv M)
    (hguard : Eval M (guardEnv T x hr hx) ss (pureGuard cnExp p a))
    (hFlen : M.length F=suc M n) (hFmark : M.bit n F) :
    ∃ W,Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (validNativeTraceFormula .search) := by
  let BF:=basic_facts M HV ss
  by_cases hn:M.le n T
  · exact native_valid_at M HV C E0 hC E F hE hLen n T hFlen hFmark
      (B_nativeEvalAt_time_guard M HV p a hp hB C n T x hr hx ss hguard hn)
  · have ht:M.le T n := (BF.B10 n T).resolve_left hn
    obtain ⟨Fs,Ws,Hs⟩:=prefix_time_history M HV p a hp hB C E0 hC T x hr hx F ss hguard
    let H : NativePackedRows M C T T Fs Ws := ⟨Hs.length,Hs.marker,Hs.rank,Hs.shape,Hs.init,Hs.step⟩
    obtain ⟨Wl,Hl⟩:=native_rows_extend M HV C T n T Fs F Ws ht (le_suc BF _ _ (le_refl BF _)) Hs.agreement H
    exact ⟨Wl,native_rows_valid M HV C E0 hC E F Wl hE hLen n T hFlen hFmark Hl⟩

/-- The single original BGrant at positive rational scale entails EVERY
    separately fixed legal native grant at the identical rational guard,
    on arbitrary actually marked input, not just polynomial-in-prefix hosts. -/
theorem B_native_fixed_grant (M : Model) (HV : Satisfies M V0.Axiom)
    (p a : Nat) (hp:0<p)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (E0 : Bits) (C : Code) (hC : parseMarked .search E0=some C) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant p a E0 C) := by
  have he : fixedPrefixGrant p a E0 C=literalGrant p a E0 C := rfl
  rw [he]
  intro n s H
  have hAnte : Eval M n s (literalAnte p a E0) := H
  have hWord := word_matrix_model M HV n s E0 1 hAnte.2.1
  have hF : M.length (s 0)=suc M (n 4) ∧ M.bit (n 4) (s 0) := hAnte.2.2
  obtain ⟨W,hW⟩:=B_native_valid_any_length M HV p a hp hB C E0 hC (s 1) (s 0) hWord.2 hWord.1
    (n 4) (n 0) (n 1) (n 2) (n 3) s (prefix_guard_rebase M n s p a hAnte.1) hF.1 hF.2
  exact ⟨W,(general_grant_check_sem M C n s W).mpr hW⟩

/-- The actual interpreter stage is a semantic extension of the full
    literal fixed-search-machine family at that resource scale. -/
def interpreterFixedFamily (p a : Nat) (z : FullFormula) : Prop :=
  V0.Axiom z ∨ ∃ E0 C,parseMarked .search E0=some C ∧ z=fixedPrefixGrant p a E0 C

theorem B_stage_entails_fixed_family (M : Model) (p a : Nat) (hp:0<p)
    (H : Satisfies M (interpreterStage p a)) : Satisfies M (interpreterFixedFamily p a) := by
  have HV : Satisfies M V0.Axiom:=fun z hz=>H z (Or.inl hz)
  have hB:=H (BGrant p a) (Or.inr rfl)
  intro z hz n s
  rcases hz with hv|⟨E0,C,hC,rfl⟩
  · exact HV z hv n s
  · exact B_native_fixed_grant M HV p a hp hB E0 C hC n s

#print axioms B_native_valid_any_length
#print axioms B_native_fixed_grant
#print axioms B_stage_entails_fixed_family
end ATGPaperIIIInterpreterSchedule
