import PaperIVMCVPGeometricSentence1098
namespace ATG.PaperIVMCVPGeometricSentence1098
open ATG.TwoSorted FullFormula
def termScopedB (num str:Nat) : NTerm→Bool
  | .var i => decide (i<num)
  | .length i => decide (i<str)
  | .zero | .one => true
  | .add a b | .mul a b => termScopedB num str a && termScopedB num str b
def formulaScopedB (num str:Nat) : Formula→Bool
  | .falsum | .truth => true
  | .eq a b | .le a b => termScopedB num str a && termScopedB num str b
  | .strEq a b => decide (a<str) && decide (b<str)
  | .bit a i => termScopedB num str a && decide (i<str)
  | .not p => formulaScopedB num str p
  | .and p q | .or p q | .implies p q => formulaScopedB num str p && formulaScopedB num str q
  | .allLE t p | .someLE t p => termScopedB num str t && formulaScopedB (num+1) str p
def fullScopedB (num str:Nat) : FullFormula→Bool
  | .bounded p => formulaScopedB num str p
  | .falsum | .truth => true
  | .and p q | .or p q | .implies p q => fullScopedB num str p && fullScopedB num str q
  | .not p => fullScopedB num str p
  | .allN p | .someN p => fullScopedB (num+1) str p
  | .allS p | .someS p => fullScopedB num (str+1) p
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem geometricSentence_closed : fullScopedB 0 0 geometricSentence=true := by decide
#print axioms geometricSentence_closed
end ATG.PaperIVMCVPGeometricSentence1098

