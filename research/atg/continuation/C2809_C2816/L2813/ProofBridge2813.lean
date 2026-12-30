import Conventional2813
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2693
open Arithmetic (feval)
set_option maxHeartbeats 4000000

-- Formula-specific transport from actual PA-model equivalence to
-- the exact Hilbert derivability. Completeness is explicitly external.
theorem equivalent_proof2813 (hc:HilbertComplete2805){f g:DFormula}
    (h:∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),feval A ρ f↔feval A ρ g):
    Nonempty (HilbertPA f)↔Nonempty (HilbertPA g):=by
  constructor
  · rintro ⟨p⟩;exact hc _ (fun A P ρ=>(h A P ρ).mp (hilbert_sound2805 A P ρ p))
  · rintro ⟨p⟩;exact hc _ (fun A P ρ=>(h A P ρ).mpr (hilbert_sound2805 A P ρ p))

theorem positive_proof_equiv2813 (hc:HilbertComplete2805):
    Nonempty (HilbertPA PA_TDec)↔Nonempty (HilbertPA PA_PureSigma22813):=
  equivalent_proof2813 hc actual_PA_pureSigma2_2813

theorem negative_proof_equiv2813 (hc:HilbertComplete2805):
    Nonempty (HilbertPA (.neg PA_TDec))↔Nonempty (HilbertPA PA_PurePi22813):=
  equivalent_proof2813 hc (fun A P ρ=>
    (not_congr (actual_PA_pureSigma2_2813 A P ρ)).trans (actual_PA_purePi2_2813 A ρ).symm)

-- Actual one-sided unprovability from standard truth, no completeness.
theorem PneqNP_positive_nonproof2813 (h:¬PNP.Complexity.PeqNP):
    ¬Nonempty (HilbertPA PA_TDec) ∧ ¬Nonempty (HilbertPA PA_PureSigma22813):=by
  constructor
  · rintro ⟨p⟩
    exact h ((standard_named_PeqNP (fun _=>0)).mp
      (hilbert_sound2805 StandardNat StandardNat_PA (fun _=>(0:Nat)) p))
  · rintro ⟨p⟩
    exact h ((standard_Sigma2_2813 (fun _=>0)).mp
      (hilbert_sound2805 StandardNat StandardNat_PA (fun _=>(0:Nat)) p))

theorem PeqNP_negative_nonproof2813 (h:PNP.Complexity.PeqNP):
    ¬Nonempty (HilbertPA (.neg PA_TDec)) ∧ ¬Nonempty (HilbertPA PA_PurePi22813):=by
  constructor
  · rintro ⟨p⟩
    exact (hilbert_sound2805 StandardNat StandardNat_PA (fun _=>(0:Nat)) p)
      ((standard_named_PeqNP (fun _=>0)).mpr h)
  · rintro ⟨p⟩
    exact ((standard_Pi2_2813 (fun _=>0)).mp
      (hilbert_sound2805 StandardNat StandardNat_PA (fun _=>(0:Nat)) p)) h

-- An actual nonstandard PA model of the opposite truth value is
-- sufficient and, by external completeness, necessary for independence
-- under either of the two standard truth scenarios.
theorem ordinary_indep_iff_positive_model2813 (hc:HilbertComplete2805)(h:¬PNP.Complexity.PeqNP):
    (¬Nonempty (HilbertPA PA_TDec)∧¬Nonempty (HilbertPA (.neg PA_TDec)))↔
    ∃(M:Arithmetic.{0})(P:ModelsPA M)(ρ:M.Env),feval M ρ PA_TDec:=by
  constructor
  · rintro ⟨_,hn⟩
    by_contra hno
    apply hn
    exact hc _ (fun A P ρ hp=>hno ⟨A,P,ρ,hp⟩)
  · rintro ⟨A,P,ρ,hp⟩
    exact ⟨(PneqNP_positive_nonproof2813 h).1,fun ⟨p⟩=>(hilbert_sound2805 A P ρ p) hp⟩

theorem ordinary_indep_iff_negative_model2813 (hc:HilbertComplete2805)(h:PNP.Complexity.PeqNP):
    (¬Nonempty (HilbertPA PA_TDec)∧¬Nonempty (HilbertPA (.neg PA_TDec)))↔
    ∃(M:Arithmetic.{0})(P:ModelsPA M)(ρ:M.Env),¬feval M ρ PA_TDec:=by
  constructor
  · rintro ⟨hn,_⟩
    by_contra hno
    apply hn
    exact hc _ (fun A P ρ=>by by_contra hneg;exact hno ⟨A,P,ρ,hneg⟩)
  · rintro ⟨A,P,ρ,hp⟩
    exact ⟨fun ⟨p⟩=>hp (hilbert_sound2805 A P ρ p),(PeqNP_negative_nonproof2813 h).1⟩

#print axioms positive_proof_equiv2813
#print axioms negative_proof_equiv2813
#print axioms PneqNP_positive_nonproof2813
#print axioms PeqNP_negative_nonproof2813
#print axioms ordinary_indep_iff_positive_model2813
#print axioms ordinary_indep_iff_negative_model2813
end ATG.PAResearch.L2781
