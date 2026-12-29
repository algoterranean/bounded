import NativeBounded2446
import OrdinaryCompiler2438
import SevenNativeTheory2423
import PaperIIExactSourceTransfer2434

namespace ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.C2438 ATG.SevenNativeTheory2423
open ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.ExactSourceTransfer2434
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.BinarySourceInduction1071
open ATG.PaperII.SourceOldBinding1069 PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 1500000
abbrev Bits:=PaperI.Native.Bits

theorem verifier_closure_of_complement (hc:FormedComplement):BoundedVerifierClosure := by
  intro n t p
  obtain ⟨b,v,proj,hc,hv⟩:=literal_packed_verifier hc t p
  refine ⟨⟨b,v,proj,?_,?_⟩⟩
  · intro x h
    obtain ⟨w,hw,ht⟩:=hc x h
    exact ⟨w,hw,(standard_open v _).mpr ht⟩
  · intro x w hw ht
    exact hv x w hw ((standard_open v _).mp ht)

/-- Only the formed-to-machine compiler direction remains here; the
    machine-to-formed direction is the independent checked A2438 theorem. -/
theorem verifier_closure_of_actual_NPcoNP (h:ActualNPCoNP)
    (forward:∀ {n:Nat}(P:Args n→Prop),FormedNP P→TupleNP P):
    BoundedVerifierClosure :=
  verifier_closure_of_complement (formed_complement_of_actual h ⟨forward,tuple_complete⟩)

/-- Actual old source hull, not an arbitrary assumed T2 model. Every
    true universally closed bounded matrix and inherited bounded IND
    instance is satisfied once strict open-existential agreement is shown. -/
theorem source_T2_model (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (hPH:BoundedVerifierClosure):
    Models (sourceBinary U g cl) T2PlusExtra := by
  refine ⟨exact_source_ax U g cl,?_⟩
  intro f hf
  rcases hf with hf|hf
  · obtain ⟨n,p,hp,rfl⟩:=hf
    exact closed_true_universal_bounded U g (sourceClosed U g cl) hstrict hPH p hp
  · obtain ⟨n,p,rfl⟩:=hf
    exact closed_bounded_ordinary_source U g (sourceClosed U g cl) hstrict hPH p

theorem U3_from_actual_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (hPH:BoundedVerifierClosure)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  actual_nonproof_neg (source_T2_model U g cl hstrict hPH)
    (exact_source_terminal U g cl hterm)

theorem I4_from_actual_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (hPH:BoundedVerifierClosure)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hneg:¬Holds standardStructure Fin.elim0 BinaryTDec):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  ⟨actual_nonproof_pos t2Plus_standard hneg,
  U3_from_actual_source U g cl hstrict hPH hterm⟩

theorem U3_from_NPcoNP_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (h:ActualNPCoNP)(forward:∀ {n:Nat}(P:Args n→Prop),FormedNP P→TupleNP P)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  U3_from_actual_source U g cl hstrict (verifier_closure_of_actual_NPcoNP h forward) hterm

theorem I4_from_NPcoNP_source (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (hstrict:StrictAgreement U g (sourceClosed U g cl))
    (h:ActualNPCoNP)(forward:∀ {n:Nat}(P:Args n→Prop),FormedNP P→TupleNP P)
    (hterm:∀ (n:ATG.TwoSorted.NEnv (oldModel U g cl))
      (s:ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hneg:¬Holds standardStructure Fin.elim0 BinaryTDec):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_from_actual_source U g cl hstrict (verifier_closure_of_actual_NPcoNP h forward) hterm hneg

#print axioms verifier_closure_of_complement
#print axioms verifier_closure_of_actual_NPcoNP
#print axioms source_T2_model
#print axioms U3_from_NPcoNP_source
#print axioms I4_from_NPcoNP_source
end
end ATG.PaperII.NativeT2Assembly2446
