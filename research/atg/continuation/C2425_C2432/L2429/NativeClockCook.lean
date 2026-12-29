import HistoricalCookCNF
import PaperIVNativeCoordinate1089

/-! The archive's genuine fixed clock verifier is converted to the original
Paper II unary-token SAT grammar, rather than a new convenience SAT language.
The reduction is based on the existing native tableau circuit, not a SAT
oracle or an existential choice of accepting computation. -/
namespace ATG.PaperII.NativeClockCook2429
open ATG.PaperII ATG.PaperII.HistoricalCook2429
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088
open ATG.PaperIVNativeCoordinate1089 ATG.PaperIVExprProgram1089
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVBalanced1087
open ATG.PaperIVCounting1088 ATG.PaperIVBalanced1078
open PNP.TM PNP.Strings

def nativeFormula (V : ClockVerifier) (x : Word) : Word :=
  let C := compiled V x
  encodeCNF (lowerCNF (circuitCNF C.G (outputWire C.out)))

theorem nativeFormula_complete (V : ClockVerifier) (x : Word)
    (w : Fin (width V x) → Bool) (hw : clockAccept V x (List.ofFn w) = true) :
    ∃ a : Word, RawParser.verify (nativeFormula V x) (a ++ [true]) = true := by
  let C := compiled V x
  have hv : ATG.PaperIVExprProgram1089.value C w = true :=
    (verifier_compiled_exact V.tm x (clockBudget V x) w).mpr
      ((clockAccept_iff V x _).mp hw)
  refine ⟨List.ofFn (ATG.PaperIVCounting1088.extend C.G w),?_⟩
  change RawParser.verify (encodeCNF (lowerCNF (circuitCNF C.G (outputWire C.out))))
    (List.ofFn (ATG.PaperIVCounting1088.extend C.G w) ++ [true]) = true
  apply (historical_verify _ _).mpr
  intro i
  exact (cnf_clause_tally _ _ _).mp
    (extend_satisfies C.G (outputWire C.out) w hv i)

/-- Literal prefix of the satisfying assignment is the original
    clock-verifier certificate, independent of arbitrary auxiliary gates. -/
theorem nativeFormula_sound (V : ClockVerifier) (x a : Word)
    (h : RawParser.verify (nativeFormula V x) (a ++ [true]) = true) :
    (witnessSlice (width V x) a).length = width V x ∧
    clockAccept V x (witnessSlice (width V x) a) = true := by
  let C := compiled V x
  let d := width V x
  let k := C.gates
  change RawParser.verify (encodeCNF (lowerCNF (circuitCNF C.G (outputWire C.out))))
    (a ++ [true]) = true at h
  obtain ⟨hlen,hSat⟩ := historical_decode _ a h
  let z := readBits (d+k+1) a
  have ht : ∀ i, 1 ≤ clauseTally (circuitCNF C.G (outputWire C.out)) z i :=
    fun i => (cnf_clause_tally _ _ i).mpr (hSat i)
  let w : Fin d → Bool := ATG.PaperIVCounting1088.restrict (n:=d) (k:=k) z
  have hv : ATG.PaperIVExprProgram1089.value C w = true :=
    (satisfying_restrict C.G (outputWire C.out) z ht).1
  have hw : clockAccept V x (List.ofFn w) = true :=
    (clockAccept_iff V x _).mpr
      ((verifier_compiled_exact V.tm x (clockBudget V x) w).mp hv)
  have hs : witnessSlice d a = List.ofFn w := by
    rw [witnessSlice_exact d k a hlen]
    congr 1
    funext j
    rfl
  change (witnessSlice d a).length = d ∧ clockAccept V x (witnessSlice d a) = true
  rw [hs]
  exact ⟨by simp,hw⟩

theorem nativeFormula_iff (V : ClockVerifier) (x : Word) :
    (∃ a : Word, RawParser.verify (nativeFormula V x) (a ++ [true]) = true) ↔
    ∃ w : Word, w.length = width V x ∧ clockAccept V x w = true := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨witnessSlice (width V x) a,nativeFormula_sound V x a ha⟩
  · rintro ⟨w,hlen,ha⟩
    let f := readBits (width V x) w
    apply nativeFormula_complete V x f
    rw [ofFn_readBits _ _ hlen]
    exact ha

#print axioms nativeFormula_complete
#print axioms nativeFormula_sound
#print axioms nativeFormula_iff
end ATG.PaperII.NativeClockCook2429
