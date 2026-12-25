import PaperIVCompilerBudget1092
namespace ATG.PaperIVCircuitOutput1092
open ATG.PaperIVCompilerBudget1092 ATG.PaperIVCompiler1090
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088
open ATG.PaperIVNativeCoordinate1089 ATG.PaperIVCounting1088
open PNP.Complexity.Polynomial

def circuitOutputBudget (V : ClockVerifier) (L : Nat) :=
  D V L+gateBound V L+2+(3*gateBound V L+1)*(D V L+gateBound V L+6)

theorem circuitOutputBudget_poly (V : ClockVerifier) :
    PolyDom (circuitOutputBudget V) := by
  unfold circuitOutputBudget
  exact polyDom_add (polyDom_add (polyDom_add (D_poly V) (gateBound_poly V))
    (polyDom_const 2))
    (polyDom_mul (polyDom_add (polyDom_mul (polyDom_const 3) (gateBound_poly V))
      (polyDom_const 1)) (polyDom_add (polyDom_add (D_poly V) (gateBound_poly V)) (polyDom_const 6)))

theorem nativeCircuitRun_length (V : ClockVerifier) (x : List Bool) :
    (nativeCircuitRun V x).bits.length ≤ circuitOutputBudget V x.length := by
  rw [(nativeCircuitRun_exact V x).1,circuitInput_length]
  unfold circuitOutputBudget circuitWidth
  have h := compiled_bound V x
  have hD : width V x=D V x.length := rfl
  change D V x.length + (compiled V x).gates + 2 + ((compiled V x).gates * 3+1)*(D V x.length+(compiled V x).gates+6) ≤ _
  have hm := Nat.mul_le_mul
    (show (compiled V x).gates*3+1 ≤ 3*gateBound V x.length+1 by omega)
    (show D V x.length+(compiled V x).gates+6 ≤ D V x.length+gateBound V x.length+6 by omega)
  omega

theorem nativeCircuitOutput_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (nativeCircuitRun V x).bits.length≤eval p x.length := by
  obtain ⟨p,hp⟩ := circuitOutputBudget_poly V
  exact ⟨p,fun x=>(nativeCircuitRun_length V x).trans (hp x.length)⟩
#print axioms circuitOutputBudget_poly
#print axioms nativeCircuitRun_length
#print axioms nativeCircuitOutput_polynomial
end ATG.PaperIVCircuitOutput1092
