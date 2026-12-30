import PCM3022
import AliasBounded3022
import IOUSActualModel2445
import IOUSStrictCook2446
import NativeBounded2446

namespace A3022
open A3006 A3014
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.IOUSNative2421
open ATG.PaperII.IOUSStrictCook2421 ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.DynamicLCC
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open ATG.PaperII.PCMIndexedHull
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.BinaryPVInheritedInduction
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1500000

def ConcreteStrictCook : Prop :=
  ∀ (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g),Covers g→
    ∀ {n:Nat}(t:Term n)(p:OpenFormula (n+1))(r:Fin n→Bits→Nat),
      (∀ j,BRep U g (r j))→Nonempty (StrictCook U g t p r)

def FullT2 (M:Structure):Prop :=
    BareSharp M ∧ FullBounded M ∧
    (∀ {n:Nat}(p:BForm (n+1))(x:Env M n),Holds M x (ordinaryIND p))

/-- This uses the actual historical IO-US source, not a new assumed
    ambient-agreement or positive-model existence premise. The two
    compiler hypotheses are the historical fixed standard syntax
    interfaces discharged in C2446/C2454, or externally by Cook-Levin
    and NP=coNP collapse together with canonical Cobham translation. -/
theorem ious_positive_allFP_T2 (io:IOUS V FP H)
    (cook:ConcreteStrictCook)(hPH:BoundedVerifierClosure)(hQ:Cobham qNumerical):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g)(hg:Covers P.g)(Q:Code 5),
      (∀ x,evalCode Q x=qNumerical x) ∧
      FullOpen (model P.U P.g (actualClosed P.U P.g cl)) ∧
      FullT2 (model P.U P.g (actualClosed P.U P.g cl)) ∧
      ModelD P.U P.g hg (actualClosed P.U P.g cl) Q :=by
  obtain ⟨P,cl,hg,ht,_,hAmb⟩:=actual_ious_model_ambient io
  let C:=actualClosed P.U P.g cl
  have hStrict: StrictAgreement P.U P.g C:=by
    intro n t p
    exact strict_coord_of_cook P.U P.g C hAmb t p (cook P.U P.g cl hg t p)
  obtain ⟨Q,hQ,h⟩:=cobham_Q_model P.U P.g hg C hQ
  have hP:PackedTotal P.U P.g:=(packed_signed_iff P.U P.g hg).mpr ((signed_typed_iff P.U P.g).mpr ht)
  have ho:=actual_source_full P.U P.g cl
  have hb:FullBounded (model P.U P.g C):=
    all_alias_bounded _ (fun p h=>true_universal_bounded P.U P.g C hStrict hPH p h)
  have hi:∀ {n:Nat}(p:BForm (n+1))(x:Env (model P.U P.g C) n),Holds (model P.U P.g C) x (ordinaryIND p):=
    fun p x=>bounded_ordinary_source P.U P.g C hStrict hPH p x
  exact ⟨P,cl,hg,Q,hQ,ho.1,⟨ho.2,hb,hi⟩,h.mp hP⟩

#print axioms ious_positive_allFP_T2
end
end A3022
