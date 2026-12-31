import FixedCodeProof3293
namespace ATG.PAResearch.L3305
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2709 ATG.PAResearch.L3285 ATG.PAResearch.L3293
open Arithmetic (feval teval)
set_option maxHeartbeats 3000000
attribute [local irreducible] certBoth3293 normOf2797

-- A genuine WRONG terminal (not just accepting a bad certificate) is
-- essential for a proof-search policy that races against other checks.
theorem badProofReflection3305(hc:HilbertComplete2805)(t:PATerm)
    (trap:∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),
      feval A ρ (normOf2797 ATG.PAResearch.L2693.contradictionFormula)→
      ∃d F,F≠A.zero∧Wrong3293 A P (teval A ρ t) d F):
    ¬Nonempty (HilbertPA (fixedCert3293 t)):=by
  rintro ⟨p⟩
  apply norm_con_unprovable2805 hc
  apply hc normCon2797
  intro A P ρ
  unfold normCon2797
  change ¬feval A ρ (normOf2797 ATG.PAResearch.L2693.contradictionFormula)
  have h:=hilbert_sound2805 A P ρ p
  unfold fixedCert3293 at h
  rw [Arithmetic.substF_eval] at h
  have hb:Sound3293 A P ((Arithmetic.envT A ρ (fun _=>t)) 0)∧Total3293 A P ((Arithmetic.envT A ρ (fun _=>t)) 0):=(certBothExact3293 A P _).mp h
  have hs:Sound3293 A P (teval A ρ t):=hb.1
  intro hp
  obtain ⟨d,F,hF,hw⟩:=trap A P ρ hp
  exact hs d F hF hw

-- For an arbitrary race, a false accepted proof is insufficient: if the
-- policy suppresses it, the bad terminal implication above is missing.
theorem badProofChecker3305(hc:HilbertComplete2805)(S:DFormula)
    (reflects:∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),
      feval A ρ S→¬feval A ρ (normOf2797 ATG.PAResearch.L2693.contradictionFormula)):
    ¬Nonempty (HilbertPA S):=by
  rintro ⟨p⟩
  apply norm_con_unprovable2805 hc
  apply hc normCon2797
  intro A P ρ
  unfold normCon2797
  change ¬feval A ρ (normOf2797 ATG.PAResearch.L2693.contradictionFormula)
  exact reflects A P ρ (hilbert_sound2805 A P ρ p)

#print axioms badProofReflection3305
#print axioms badProofChecker3305
end ATG.PAResearch.L3305
