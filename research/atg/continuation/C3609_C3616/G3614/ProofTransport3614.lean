import BoundaryPIND3614
import PaidFailure3606
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.PaperII.BinarySharpSAT1071
noncomputable section

theorem UOpen_standard3614:UOpen standardStructure:=
  fun p h x=>(standard_open p x).mpr (h x)

-- Exact bare proof consequences: this is the original intrinsic Ax and
-- Derives, including PIND, not an axiom-free term-game proxy.
theorem bare_positive_split3614 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (h:Derives [] BinaryTDec):Holds P Fin.elim0 (PaidSplitD3606 dec):=
  (paidSplit_equiv3606 HU dec).mpr (closed_sound_UOpen3614 HU h)

theorem bare_negative_failure3614 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (h:Derives [] (.not BinaryTDec))(E D:P.Carrier):
    (∃F:P.Carrier,NoBase3606 P dec E D F)∨
      (∃F T w:P.Carrier,FalseNO3606 P dec E D F T w):=
  (negD_failure3606 HU dec).mp (closed_sound_UOpen3614 HU h) E D

theorem bare_negative_total3614 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (h:Derives [] (.not BinaryTDec))(E D:P.Carrier)
    (ht:∀F:P.Carrier,∃T a:P.Carrier,PaidBaseM3598 P dec E D F T a):
    ∃F T w:P.Carrier,FalseNO3606 P dec E D F T w:=
  total_baseline_failure3606 HU dec (closed_sound_UOpen3614 HU h) E D ht

theorem positive_model_no_bare_negative3614 {P:Structure}(HU:UOpen P)
    (hD:Holds P Fin.elim0 BinaryTDec):¬Derives [] (.not BinaryTDec):=
  fun h=>closed_sound_UOpen3614 HU h hD

theorem negative_model_no_bare_positive3614 {P:Structure}(HU:UOpen P)
    (hD:¬Holds P Fin.elim0 BinaryTDec):¬Derives [] BinaryTDec:=
  fun h=>hD (closed_sound_UOpen3614 HU h)

-- This is an exact representation-invariant conditional statement about
-- the original bare proof system.  A positive UOpen model is still needed.
theorem bare_independent_from_models3614 {P:Structure}(HU:UOpen P)
    (hstd:¬Holds standardStructure Fin.elim0 BinaryTDec)(hp:Holds P Fin.elim0 BinaryTDec):
    ¬Derives [] BinaryTDec∧¬Derives [] (.not BinaryTDec):=
  ⟨negative_model_no_bare_positive3614 UOpen_standard3614 hstd,
    positive_model_no_bare_negative3614 HU hp⟩

theorem bare_independent_reverse_models3614 {P:Structure}(HU:UOpen P)
    (hstd:Holds standardStructure Fin.elim0 BinaryTDec)(hn:¬Holds P Fin.elim0 BinaryTDec):
    ¬Derives [] BinaryTDec∧¬Derives [] (.not BinaryTDec):=
  ⟨negative_model_no_bare_positive3614 HU hn,
    positive_model_no_bare_negative3614 UOpen_standard3614 hstd⟩

#print axioms UOpen_standard3614
#print axioms bare_positive_split3614
#print axioms bare_negative_failure3614
#print axioms bare_negative_total3614
#print axioms positive_model_no_bare_negative3614
#print axioms negative_model_no_bare_positive3614
#print axioms bare_independent_from_models3614
#print axioms bare_independent_reverse_models3614
end
end G3510
