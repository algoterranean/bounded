import PaperIIINativeShortHostHistory
import PaperIIIInterpreterShortHost

namespace ATGPaperIIINativeZeroHostScale
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIICNBareLaws ATGPaperIIIGenericScanRows
open ATGPaperIIINativePackedLocal ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open PaperI.Native
set_option linter.unusedSimpArgs false

/-- The fixed positive unit guard is admitted at every rational scale,
    including arbitrary positive denominator. No enlarged scale needed
    for the finitely short request r=0. -/
theorem unit_guard (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (p a : Nat) :
    Eval M (guardEnv (nv M 1) (nv M 1) (nv M 1) (nv M 1)) s (pureGuard cnExp p a) := by
  let BF:=basic_facts M HV s
  let L:=cn_graphLaws M HV s
  have hRel : Rel M cnExp s (nv M 1) (nv M 2) := by
    have h:=L.forward M.zero M.one L.zero
    rw [←nv_one BF HV s,nv_add BF] at h
    exact h
  have hBracket : Bracket M cnExp s (nv M 1) (nv M 1) := by
    have hW : M.le (nv M 2) (widthM M (nv M 1)) := by
      unfold widthM
      rw [nv_add BF,←nv_suc]
      exact nv_le BF _ _ (by decide)
    refine ⟨nv M 2,hW,hRel,nv_strict BF _ _ (by decide),Or.inr ⟨M.zero,BF.B9 _,M.one,?_,rfl,L.zero⟩⟩
    rw [nv_one BF HV s]; exact le_refl BF _
  apply (pureGuard_model M _ s p a).mpr
  change M.le (nv M 1) (nv M 1) ∧ strict M M.zero (nv M 1) ∧
    M.le (powM M (nv M 1) a) (powM M (nv M 1) p) ∧ _ ∧ _
  rw [powM_nv BF HV s,powM_nv BF HV s,Nat.one_pow,Nat.one_pow]
  exact ⟨le_refl BF _,nv_strict BF 0 1 (by decide),le_refl BF _,hBracket,hBracket⟩

/-- The zero-block case is a genuine fixed finite native one-step history
    on a raw-empty marked host, obtained using the same B grant at its
    fixed positive unit guard. No fabricated trace. -/
theorem B_zero_short_host_history (M : Model) (HV : Satisfies M V0.Axiom) (p a : Nat) (hp : 0<p)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (E0 : Bits) (hC : parseMarked .search E0=some C) (X : M.Str) :
    ∃ F W,ShortHostHistory M C M.zero X F W := by
  let s : SEnv M:=fun _=>X
  let BF:=basic_facts M HV s
  let K:=max 4 C.q
  let one:=nv M 1
  have hpos : strict M M.zero one := nv_strict BF 0 1 (by decide)
  obtain ⟨hq,hn,hT⟩:=fixedCode_small_power M HV s one C hpos
  have hN0 : M.le (shortRaw M M.zero) (powM M (M.add (suc M one) (suc M one)) K) := by
    unfold shortRaw
    rw [BF.B5];exact BF.B9 _
  have hT0 : M.le (shortTime M M.zero) (powM M (M.add (suc M one) (suc M one)) K) := by
    apply le_trans BF HV s _ _ _ _ hT
    unfold shortTime shortRaw
    rw [BF.B5]
    exact suc_le_suc BF _ _ (BF.B9 _)
  obtain ⟨F,hF⟩:=host_full_create M HV M.zero X
  have hEval:=B_nativeEvalAt_bounded M HV p a K hp (by dsimp [K];omega) hB C
    (shortRaw M M.zero) (shortTime M M.zero) one one one one s (unit_guard M HV s p a) hpos hq hN0 hT0
  obtain ⟨W,hL,hM,hR,hS,hI,hStep⟩:=native_packed_local_at M HV C E0 hC _ _ F hEval
  exact ⟨F,W,hF,hL,hM,hR,hS,hI,hStep,packed_head_time_bound M HV C _ _ F W hI hStep⟩

theorem B_short_host_history_all (M : Model) (HV : Satisfies M V0.Axiom) (p a : Nat) (hp:0<p)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (E0 : Bits) (hC : parseMarked .search E0=some C)
    (r x hr hx : M.Num) (X : M.Str)
    (hguard : Eval M (guardEnv r x hr hx) (fun _=>X) (pureGuard cnExp p a)) :
    ∃ F W,ShortHostHistory M C r X F W := by
  let BF:=basic_facts M HV (fun _=>X)
  by_cases h:r=M.zero
  · subst r;exact B_zero_short_host_history M HV p a hp hB C E0 hC X
  · exact B_short_host_history M HV p a hp hB C E0 hC r x hr hx X hguard ⟨BF.B9 _,Ne.symm h⟩

end ATGPaperIIINativeZeroHostScale
#print axioms ATGPaperIIINativeZeroHostScale.unit_guard
#print axioms ATGPaperIIINativeZeroHostScale.B_zero_short_host_history
#print axioms ATGPaperIIINativeZeroHostScale.B_short_host_history_all
