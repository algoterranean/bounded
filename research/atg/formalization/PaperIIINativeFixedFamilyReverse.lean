import PaperIIINativeArbitraryPrefixScale
import PaperIIIGenericScanSource

namespace ATGPaperIIINativeFixedFamilyReverse
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIICNClosedGuard
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanHost ATGPaperIIIGenericScanGrant
open ATGPaperIIINativeOnly ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterCode
open ATGPaperIIINativeZeroHostScale ATG.GuardedResourcePrograms
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option linter.unusedSimpArgs false

/-- Translate a genuine block-count guard into the same rational time
    guard at T=1+24*r, by actual pure-number host padding. The zero case
    uses the always-admitted unit guard. No trace is changed. -/
theorem block_time_guard_exists (M : Model) (HV : Satisfies M V0.Axiom) (p a : Nat) (hp : 0<p)
    (n : NEnv M) (s : SEnv M) (H : Eval M n s (pureGuard cnExp p a)) :
    ∃ host hT hx,Eval M (guardEnv (timeM M (n 0)) host hT hx) s (pureGuard cnExp p a) := by
  let BF:=basic_facts M HV s
  by_cases h0:n 0=M.zero
  · have hTime : timeM M (n 0)=nv M 1 := by
      rw [h0]
      unfold timeM
      rw [BF.B5,BF.B3,nv_one BF HV s]
    exact ⟨nv M 1,nv M 1,nv M 1,hTime.symm ▸ unit_guard M HV s p a⟩
  · have hr : strict M M.zero (n 0) := ⟨BF.B9 _,Ne.symm h0⟩
    obtain ⟨C,hDC,hconst⟩:=padding_constant 4 p a hp
    have HG:=(pureGuard_rebase M n s p a).mp H
    have hTime : timeM M (n 0)=ATGPaperIIIGenericScanGlobal.timeM M (n 0) := by
      unfold timeM ATGPaperIIIGenericScanGlobal.timeM suc
      exact add_comm BF HV s _ _
    obtain ⟨hT,hX,hG⟩:=literal_host_padding BF HV s (n 0) (n 1) (n 2) (n 3)
      (timeM M (n 0)) 4 C p a HG hr (hTime.symm ▸ scan_time_poly M HV s (n 0) hr) hDC hconst
    exact ⟨powM M (M.add (suc M (n 1)) (suc M (n 1))) C,hT,hX,hG⟩

/-- The exact fixedPrefixGrant in the earlier actual family suffices for
    the exact block-host prefixGrant at the same rational guard. The two
    definable marked words are created by bare V0 comprehension. -/
theorem fixed_grant_implies_block_prefix (M : Model) (HV : Satisfies M V0.Axiom)
    (p a : Nat) (hp : 0<p) (E0 : Bits) (C : Code) (hC : parseMarked .search E0=some C)
    (hFixed : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant p a E0 C)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (prefixGrant p a E0 C) := by
  have he : fixedPrefixGrant p a E0 C=literalGrant p a E0 C := rfl
  rw [he] at hFixed
  intro n s hg
  have hguard : Eval M n s (pureGuard cnExp p a) := hg
  obtain ⟨host,hT,hx,hG⟩:=block_time_guard_exists M HV p a hp n s hguard
  obtain ⟨F,hF⟩:=host_full_create M HV (n 1) (s 0)
  obtain ⟨body,hbody,_,_,_,_⟩:=parseMarked_exact hC
  have hmark : ∃ k,E0.length=k+1 ∧ bitAt E0 k := by
    let L := List.replicate C.q true++false::body
    refine ⟨L.length,?_ ,?_⟩
    · rw [hbody];simp [L,mark,Nat.add_assoc]
    · rw [hbody]; change bitAt (mark L) L.length; simp [mark,bitAt]
  obtain ⟨E,hE,hWord⟩:=fixedWord_create M HV E0 s hmark
  let nn:=grantEnv (timeM M (n 0)) host hT hx (M.mul (nv M 24) (n 1))
  let ss:=pairEnv F E
  have hG' : Eval M nn ss (pureGuard cnExp p a) := by
    apply (pureGuard_string_rebase M nn s ss p a).mp
    apply (pureGuard_rebase M nn s p a).mpr
    exact hG
  have hAnte : Eval M nn ss (literalAnte p a E0) :=
    ⟨hG',hWord nn ss 1 rfl,⟨hF.1,hF.2.1⟩⟩
  obtain ⟨W,hW⟩:=hFixed nn ss hAnte
  have hTrace := (grant_check_sem M C nn E W F).mp hW
  let tt:=push W (push E (push F s))
  exact ⟨F,E,W,(host_check_sem M n tt).mpr hF,hWord n tt 1 rfl,
    (prefix_check_sem M C n tt).mpr hTrace⟩

theorem fixed_family_implies_B (M : Model) (HV : Satisfies M V0.Axiom) (p a : Nat) (hp : 0<p)
    (hAll : ∀ E C,parseMarked .search E=some C→
      ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant p a E C)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a) :=
  fixed_grant_implies_block_prefix M HV p a hp BMarked BCode BCode_valid (hAll _ _ BCode_valid)

end ATGPaperIIINativeFixedFamilyReverse
#print axioms ATGPaperIIINativeFixedFamilyReverse.block_time_guard_exists
#print axioms ATGPaperIIINativeFixedFamilyReverse.fixed_grant_implies_block_prefix
#print axioms ATGPaperIIINativeFixedFamilyReverse.fixed_family_implies_B
