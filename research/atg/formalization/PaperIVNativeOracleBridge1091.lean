import PaperIVOracleBudget1091
import PaperIVNativeCoordinate1089
namespace ATG.PaperIVNativeOracleBridge1091
open ATG.PaperIVOracleBudget1091 ATG.PaperIVFullOracleProtocol1091 ATG.PaperIVSourceRequests1091 ATG.PaperIVReplyCollect1091
open ATG.PaperIVNativeCoordinate1089 ATG.PaperIVNativeTableauCount1088 ATG.PaperIVNativeCounting1088
open ATG.PaperIVCounting1088 ATG.PaperIVCoordinate1087 ATG.PaperIVExprProgram1089
open PNP.Complexity.Polynomial ATG.BinaryPVCut

def nativeSourceBudget (V : ClockVerifier) (L : Nat) : Nat :=
  let U := eval V.width L+gateBound V L
  (U+1)+(2+8*U)+2+(2+8*U)*3*(2*(U+1)+1)

theorem native_source_size_bound (V : ClockVerifier) (x : List Bool) :
    (nativeSource V x).length≤nativeSourceBudget V x.length := by
  rw [nativeSource,circuitSourceBits_length]
  unfold nativeSourceBudget width
  dsimp only
  have hg := compiled_bound V x
  have h2 : eval V.width x.length+(compiled V x).gates≤eval V.width x.length+gateBound V x.length := by omega
  let u := eval V.width x.length+(compiled V x).gates
  let U := eval V.width x.length+gateBound V x.length
  change (u+1)+(2+u*8)+2+(2+u*8)*3*(2*(u+1)+1) ≤ (U+1)+(2+8*U)+2+(2+8*U)*3*(2*(U+1)+1)
  have hu : u≤U := h2
  have hA : 2+u*8≤2+8*U := by omega
  have hB : 2*(u+1)+1≤2*(U+1)+1 := by omega
  have hM := Nat.mul_le_mul (Nat.mul_le_mul_right 3 hA) hB
  omega

theorem nativeSourceBudget_poly (V : ClockVerifier) : PolyDom (nativeSourceBudget V) := by
  let U := fun L=>eval V.width L+gateBound V L
  have hU : PolyDom U := polyDom_add (polyDom_eval V.width) (gateBound_poly V)
  have h1 : PolyDom (fun L=>U L+1) := polyDom_add hU (polyDom_const 1)
  have h2 : PolyDom (fun L=>2+8*U L) := polyDom_add (polyDom_const 2) (polyDom_mul (polyDom_const 8) hU)
  have h3 : PolyDom (fun L=>2*(U L+1)+1) := polyDom_add (polyDom_mul (polyDom_const 2) h1) (polyDom_const 1)
  exact polyDom_add (polyDom_add (polyDom_add h1 h2) (polyDom_const 2))
    (polyDom_mul (polyDom_mul h2 (polyDom_const 3)) h3)

theorem native_source_size_poly (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x, (nativeSource V x).length≤eval p x.length := by
  obtain ⟨p,hp⟩ := nativeSourceBudget_poly V
  exact ⟨p,fun x => (native_source_size_bound V x).trans (hp x.length)⟩

/-- The exact generated CNF source of any native clocked verifier can
be supplied to the actual field-query oracle protocol; the result is
the original accepting count, with an oracle-postprocessing bound
polynomial in the native input length. This does not charge the
compiler which generates the source; it has a separate resource proof. -/
theorem native_protocol_correct (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x O,
      (∀ s∈(sourceRequests (nativeSource V x)).requests,answerOK O s) →
      decodeBits (fullProtocol (nativeSource V x) O).answer=nativeCount V x ∧
      (fullProtocol (nativeSource V x) O).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩ := native_source_size_poly V
  obtain ⟨q,hq⟩ := fullProtocol_polynomial
  refine ⟨PNP.Complexity.Polynomial.compose q p,?_⟩
  intro x O h
  obtain ⟨he,ht⟩ := hq (nativeSource V x) O h
  refine ⟨he.trans (native_source_count V x),?_⟩
  rw [PNP.Complexity.Polynomial.eval_compose]
  exact ht.trans (eval_mono q (hp x))

#print axioms native_source_size_bound
#print axioms nativeSourceBudget_poly
#print axioms native_source_size_poly
#print axioms native_protocol_correct
end ATG.PaperIVNativeOracleBridge1091
