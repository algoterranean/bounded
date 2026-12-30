import ClosedSyntax2805
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2589
open Arithmetic (feval)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

theorem hilbert_sound2805 (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env){f:DFormula}(h:HilbertPA f):
    feval A ρ f:=by
  obtain ⟨q⟩:=hilbert_embeds h
  exact paProofPlus_sound A P q ρ

-- Gödel I for the actual closed literal sentence (soundness of PA in the
-- standard model is kernel-checked; no completeness assumed).
theorem godel_unprovable2805:¬Nonempty (HilbertPA godel2805):=by
  rintro ⟨p⟩
  let ρ:Nat→Nat:=fun _=>0
  exact ((godel_fixed2805 StandardNat StandardNat_PA ρ).mp
    (hilbert_sound2805 StandardNat StandardNat_PA ρ p))
      ((normOf_standard ρ _).mpr ⟨p⟩)

theorem godel_standard_true2805 (ρ:Nat→Nat):feval StandardNat ρ godel2805:=
  (godel_fixed2805 StandardNat StandardNat_PA ρ).mpr (fun h=>
    godel_unprovable2805 ((normOf_standard ρ _).mp h))

theorem godel_not_refutable2805:¬Nonempty (HilbertPA (.neg godel2805)):=by
  rintro ⟨p⟩
  exact (hilbert_sound2805 StandardNat StandardNat_PA (fun _=>(0:Nat)) p)
    (godel_standard_true2805 (fun _=>0))

theorem godel_independent2805:
    FBound2805 0 godel2805 ∧
    (∀ρ:Nat→Nat,feval StandardNat ρ godel2805) ∧
    ¬Nonempty (HilbertPA godel2805) ∧ ¬Nonempty (HilbertPA (.neg godel2805)):=
  ⟨godel_closed2805,godel_standard_true2805,godel_unprovable2805,godel_not_refutable2805⟩

-- Only the external first-order completeness theorem remains as
-- an interface for this actual normalized Gödel II proof. The diagonal
-- sentence and all derivability conditions are now established.
def HilbertComplete2805:Prop:=
  ∀f:DFormula,(∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),feval A ρ f)→Nonempty (HilbertPA f)

theorem norm_con_implies_godel2805 (hc:HilbertComplete2805):
    ∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),feval A ρ normCon2797→feval A ρ godel2805:=by
  have ha:Nonempty (HilbertPA (.imp godel2805 (.neg (normOf2797 godel2805)))):=
    hc _ (fun A P ρ=>(godel_fixed2805 A P ρ).mp)
  have hb:Nonempty (HilbertPA (.imp (normOf2797 godel2805)
      (.imp (.neg (normOf2797 godel2805)) contradictionFormula))):=
    hc _ (by intro A P ρ h hn; exact (hn h).elim)
  obtain ⟨pa⟩:=ha
  obtain ⟨pb⟩:=hb
  intro A P ρ hcon
  by_contra hn
  have hp:feval A ρ (normOf2797 godel2805):=by
    by_contra hneg
    exact hn ((godel_fixed2805 A P ρ).mpr hneg)
  have hpp:feval A ρ (normOf2797 (normOf2797 godel2805)):=normHBL3_fixed A P ρ _ hp
  have hpa:=normHBL1_fixed A P ρ pa
  have hna:feval A ρ (normOf2797 (.neg (normOf2797 godel2805))):=
    normHBL2_fixed A P ρ godel2805 (.neg (normOf2797 godel2805)) hpa hp
  have hpb:=normHBL1_fixed A P ρ pb
  have hpb':feval A ρ (normOf2797 (.imp (.neg (normOf2797 godel2805)) contradictionFormula)):=
    normHBL2_fixed A P ρ (normOf2797 godel2805) (.imp (.neg (normOf2797 godel2805)) contradictionFormula) hpb hpp
  exact hcon (normHBL2_fixed A P ρ (.neg (normOf2797 godel2805)) contradictionFormula hpb' hna)

theorem norm_con_unprovable2805 (hc:HilbertComplete2805):¬Nonempty (HilbertPA normCon2797):=by
  rintro ⟨pc⟩
  apply godel_unprovable2805
  exact hc _ (fun A P ρ=>norm_con_implies_godel2805 hc A P ρ (hilbert_sound2805 A P ρ pc))

theorem norm_con_independent2805 (hc:HilbertComplete2805):
    FBound2805 0 normCon2797 ∧ (∀ρ:Nat→Nat,feval StandardNat ρ normCon2797) ∧
    ¬Nonempty (HilbertPA normCon2797) ∧ ¬Nonempty (HilbertPA (.neg normCon2797)):=
  ⟨normCon_closed2805,normCon_standard,norm_con_unprovable2805 hc,normCon_not_refutable⟩

#print axioms hilbert_sound2805
#print axioms godel_unprovable2805
#print axioms godel_standard_true2805
#print axioms godel_not_refutable2805
#print axioms godel_independent2805
#print axioms norm_con_implies_godel2805
#print axioms norm_con_unprovable2805
#print axioms norm_con_independent2805
end ATG.PAResearch.L2781
