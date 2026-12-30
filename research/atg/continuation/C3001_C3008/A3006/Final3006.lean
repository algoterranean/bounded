import Binary3006
import PackTotal3006
namespace A3006
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinarySharpSAT1071 ATG.BinaryPVFOL
noncomputable section

theorem historical_binary_packed_iff (U:Large Bits)(g:Nat→Routine)
    (cl:CNClosed U g)(hg:Covers g)(C:BClosed U g):
    Holds (BinaryStructure1071.model U g C) Fin.elim0 BinaryTDec↔PackedTotal U g:=
  (actual_binary_signed_iff U g cl hg C).trans (packed_signed_iff U g hg).symm

#print axioms historical_binary_packed_iff
end
end A3006
