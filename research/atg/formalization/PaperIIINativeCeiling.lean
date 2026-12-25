import PaperIIINativeStaticChecker
import PaperIIIGenericScanSource

namespace ATGPaperIIINativeCeiling
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIIGenericScanHost ATGPaperIIIGenericScanGrant ATGPaperIIINativeScanFormula
open ATGPaperIIINativeStaticChecker
open ATG.GuardedResourcePrograms

/-- The actual old-language fixed-word antecedent determines its literal
    length and every standard coordinate, including out-of-range zeros. -/
theorem word_matrix_model (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (L : Bits) (j : Nat)
    (H : Eval M n s (fixedWordMatrix L j)) :
    M.length (s j)=nv M L.length ∧ FixedBits M (s j) L := by
  let BF:=basic_facts M HV s
  simp only [fixedWordMatrix,PaperI.NativeFormula.and,eq,len,numeral,all,imp,lt,iff,
    bit,Eval,evalTerm,push,evalNatTerm_generic] at H
  obtain ⟨hL,H⟩:=H
  refine ⟨hL,?_⟩
  intro i
  by_cases hi:i<L.length
  · have hb:=nv_strict BF i _ hi
    have HH:=H (nv M i) hb.1 hb
    have he : (Eval M (push (nv M i) n) s (fixedOne (trueIndices L) (fun d=>.var (d-1)) 1)) ↔
        bitAt L i := by
      rw [fixedOne_model]
      simp only [evalTerm,push,Nat.sub_self,if_true,numeral_eq BF]
      constructor
      · rintro ⟨k,hk,rfl⟩
        simpa [trueIndices,hi,bitAt] using hk
      · intro h
        exact ⟨i,by simpa [trueIndices,hi,bitAt] using h,rfl⟩
    exact ⟨fun h=>he.mp (HH.1 h),fun h=>HH.2 (he.mpr h)⟩
  · have hle : M.le (M.length (s j)) (nv M i) := by rw [hL];exact nv_le BF _ _ (by omega)
    have hn : ¬M.bit (nv M i) (s j) := fun h=>(BF.L1 _ _ h).2 (BF.B7 _ _ (BF.L1 _ _ h).1 hle)
    have hfalse : ¬bitAt L i := by
      have h : L.length ≤ i := by omega
      simp [bitAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr h]
    exact ⟨fun h=>False.elim (hn h),fun h=>False.elim (hfalse h)⟩

theorem general_grant_check_sem (M : Model) (C : Code) (n : NEnv M) (s : SEnv M) (W : M.Str) :
    Eval M n (push W s) (literalCheck C) ↔
    Eval M (env (nv M C.q) (nv M (width C.q)) (n 4) (n 0)) (strings (s 1) W (s 0))
      (validNativeTraceFormula .search) := by
  unfold literalCheck
  rw [eval_subBound]
  have hn : subNEnv M n (push W s)
      (fun j=>if j=0 then numeral C.q 0 else if j=1 then numeral (width C.q) 0 else
        if j=2 then .var 4 else .var 0)=env (nv M C.q) (nv M (width C.q)) (n 4) (n 0) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;>
      simp [subNEnv,env,h0,h1,h2,numeral,evalNatTerm_generic,evalTerm] <;> rfl
  have hs : subSEnv M (push W s) (fun j=>if j=0 then 2 else if j=1 then 0 else 1)=
      strings (s 1) W (s 0) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [subSEnv,strings,push,h0,h1]
  rw [hn,hs]

/-- Exact original all-fixed-code grant in the original old language,
    obtained from the actual literal MCVP axiom over bare V0. Arbitrary
    resource guard and all original numeric/string assignments. -/
theorem TV0_native_fixed_grant (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (p d : Nat) (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant p d E0 C) := by
  have he : fixedPrefixGrant p d E0 C=literalGrant p d E0 C := rfl
  rw [he]
  intro n s H
  have hAnte : Eval M n s (literalAnte p d E0) := H
  have hWord := word_matrix_model M HV n s E0 1 hAnte.2.1
  have hF : M.length (s 0)=suc M (n 4) ∧ M.bit (n 4) (s 0) := hAnte.2.2
  obtain ⟨W,hW⟩:=TV0_native_valid M HV hTV C E0 hp (s 1) (s 0) hWord.2 hWord.1 (n 4) (n 0) hF.1 hF.2
  exact ⟨W,(general_grant_check_sem M C n s W).mpr hW⟩

end ATGPaperIIINativeCeiling
#print axioms ATGPaperIIINativeCeiling.word_matrix_model
#print axioms ATGPaperIIINativeCeiling.general_grant_check_sem
#print axioms ATGPaperIIINativeCeiling.TV0_native_fixed_grant
