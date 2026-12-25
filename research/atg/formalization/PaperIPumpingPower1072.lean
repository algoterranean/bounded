import PaperIIICNBareLaws

/-! Exact numerical part of the unary pumping reversal in actual bare V0
models, using the literal CN exponentiation graph, not ambient standard
exponentiation. -/
namespace ATG.PaperIPumpingPower1072
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws

def EXP : FullFormula := .allN (.someN (.bounded (GraphAt cnExp (free 1) (free 0) 0)))

theorem EXP_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s EXP ↔ ∀ j : M.Num,∃ v : M.Num, Rel M cnExp s j v := by
  simp only [EXP,Holds,graphAt_eval,free,evalTerm,push]

theorem next_power (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (p : M.Num) (hp : M.le M.one p) :
    ∃ j n : M.Num, Rel M cnExp s j n ∧ strict M p n ∧ M.le n (M.add p p) := by
  let F := basic_facts M HV s
  let L := cn_graphLaws M HV s
  obtain ⟨h,_,v,_,hgv,hpv,hprev⟩ := bracket_total F HV s cnExp L p
  rcases hprev with h0|⟨k,hk,u,hu,he,hgu⟩
  · subst h
    have hv := L.functional _ _ _ hgv L.zero
    subst v
    exact False.elim (hpv.2 (F.B7 _ _ hpv.1 hp))
  · have hv := L.functional _ _ _ hgv (he ▸ L.forward _ _ hgu)
    refine ⟨h,v,hgv,hpv,?_⟩
    rw [hv]
    exact le_trans F HV s _ _ _ (add_le_add_right F HV s u p u hu)
      (add_le_add_left F HV s u p p hu)

theorem next_power_descent (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (j n J : M.Num) (hn : Rel M cnExp s j n) (hJ : M.le J j) :
    ∃ w, M.le w n ∧ Rel M cnExp s J w :=
  powers_below (basic_facts M HV s) HV s cnExp (cn_graphLaws M HV s) j n hn J hJ

theorem pumped_between_impossible (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (j n p d : M.Num) (hn : Rel M cnExp s j n)
    (hp : strict M p n) (hd : strict M M.zero d) (hdp : M.le d p) :
    ¬ Pow2M M (M.add n d) := by
  let F := basic_facts M HV s
  intro H
  have hnd : strict M n (M.add n d) := by
    have ht := add_strict_left F HV s M.zero d n hd
    rw [F.B3] at ht
    exact ht
  have hgap := pow2_gap F HV s n (M.add n d) (cn_image_pow2 F HV s j n hn) H hnd
  rw [two_mul F HV s] at hgap
  have hdn : strict M d n := ⟨le_trans F HV s _ _ _ hdp hp.1, fun e => hp.2 (F.B7 _ _ hp.1 (e ▸ hdp))⟩
  -- The preceding comparison can also be obtained by monotonicity and asymmetry.
  have hlt := add_strict_left F HV s d n n hdn
  exact hlt.2 (F.B7 _ _ hlt.1 hgap)

#print axioms EXP_semantics
#print axioms next_power
#print axioms next_power_descent
#print axioms pumped_between_impossible
end ATG.PaperIPumpingPower1072
