import PaperIVCompilerBudget1092
import PaperIVCoordinateFixedBitVerify1088

namespace ATG.PaperIVClassBoundary1092
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeCoordinate1089
open ATG.PaperIVCountingReduction1088 ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1088 ATG.PaperIVFixedWitness1088
open PNP.TM PNP.Complexity.Polynomial

/-- The exact native-verifier reduction is already constructed. The only
remaining premise here is its clean native-machine polynomial implementation;
no independent Cook reduction or extra count-preservation premise is needed. -/
theorem hashHard_of_exact_compiler (d : Nat) (hd : 2≤d)
    (hc : ∀ V : ClockVerifier,CleanPolyTimeFunction (nativeQuery V)) :
    HashHard (acceptedCount d) := by
  intro f hf
  obtain ⟨V,hV⟩ := hf
  exact ⟨nativeQuery V,hc V,fun x=>(hV x).symm.trans (native_query_count V x d hd).symm⟩

theorem modHard_of_exact_compiler (p d : Nat) (hd : 2≤d)
    (hc : ∀ V : ClockVerifier,CleanPolyTimeFunction (nativeQuery V)) :
    ModHard p (fun x=>modAccept p d x=true) := by
  have h := hashHard_modHard (acceptedCount d) p (hashHard_of_exact_compiler d hd hc)
  intro L hL
  obtain ⟨r,hr,hR⟩ := h L hL
  exact ⟨r,hr,fun x=>(hR x).trans (by simp [modAccept])⟩

/-- The semantic/membership bridge is also complete, with only one exact
polynomial native realization of the measured bit-pass predicate required. -/
theorem hashP_of_exact_checker (triple : Bool) (V : ClockVerifier)
    (hw : ∀ k,eval V.width k=k)
    (hv : ∀ x w,w.length=x.length →
      clockAccept V x w=(fixedBitVerify triple x w).1) :
    InHashP (acceptedCount (radix triple)) := by
  apply coordinate_hashP_of_native V _ hw
  intro x w h
  exact (hv x w h).trans (fixedBitVerify_exact triple x w).1

theorem modP_of_exact_checker (p : Nat) (triple : Bool) (V : ClockVerifier)
    (hw : ∀ k,eval V.width k=k)
    (hv : ∀ x w,w.length=x.length →
      clockAccept V x w=(fixedBitVerify triple x w).1) :
    InModP p (fun x=>modAccept p (radix triple) x=true) := by
  obtain ⟨W,hW⟩ := hashP_mod _ p (hashP_of_exact_checker triple V hw hv)
  exact ⟨W,fun x => (by simpa [modAccept] using hW x)⟩

theorem class_exact_boundary (p : Nat) (triple : Bool)
    (hc : ∀ W : ClockVerifier,CleanPolyTimeFunction (nativeQuery W))
    (V : ClockVerifier) (hw : ∀ k,eval V.width k=k)
    (hv : ∀ x w,w.length=x.length →
      clockAccept V x w=(fixedBitVerify triple x w).1) :
    InHashP (acceptedCount (radix triple)) ∧ HashHard (acceptedCount (radix triple)) ∧
    InModP p (fun x=>modAccept p (radix triple) x=true) ∧
      ModHard p (fun x=>modAccept p (radix triple) x=true) := by
  have hd : 2≤radix triple := by cases triple <;> decide
  exact ⟨hashP_of_exact_checker triple V hw hv,hashHard_of_exact_compiler _ hd hc,
    modP_of_exact_checker p triple V hw hv,modHard_of_exact_compiler p _ hd hc⟩

#print axioms hashHard_of_exact_compiler
#print axioms modHard_of_exact_compiler
#print axioms hashP_of_exact_checker
#print axioms modP_of_exact_checker
#print axioms class_exact_boundary
end ATG.PaperIVClassBoundary1092
