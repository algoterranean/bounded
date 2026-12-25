import PaperIIINativeOnly
import StandardV0

namespace ATGPaperIIINativeOnlyStandard
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.CanonicalStrings ATG.NonstandardStrings
open PaperI.Native PaperI.NativeFormula ATGPaperIIIV0Arith ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIModNative ATGPaperIIINativeScanFormula ATGPaperIIINativeOnly

def stdListInclusion : InitialEmbedding stdCanonical listModel where
  num := id
  str := Subtype.val
  num_injective := fun {_ _} h=>h
  str_injective := fun {_ _} h=>Subtype.ext h
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _=>rfl
  map_mul := fun _ _=>rfl
  map_length := fun _=>rfl
  map_le := fun _ _=>Iff.rfl
  map_bit := fun i w=>by
    change ((w.val[(show Nat from i)]?).getD false=true) ↔ (w.val.getD i false=true)
    rw [List.getD_eq_getElem?_getD]
  num_initial := fun _ y _=>⟨y,rfl⟩

/-- Every native-only witness accepted in the actual standard canonical model
    passes the existing executable native machine checker. -/
theorem nativeOnly_standard_actual (m : Nat) (hm : 0<m) (X Y : stdCanonical.Str)
    (x r : Nat) (hr : r≤x)
    (hY : Eval stdCanonical (pairEnv r x) (fun i=>if i=0 then X else Y) (nativeOnlySpec m)) :
    checkPackedTrace .search (markedCode m) (mark (host X.val x)) (1+24*r) Y.val=true := by
  obtain ⟨Z,hZ,hPhysical⟩ := nativeOnlySpec_project stdCanonical std_satisfies_V0 m hm
    (pairEnv r x) X Y hY
  have hz := (stdListInclusion.bounded_absoluteness (modFormula m) (pairEnv r x)
    (fun i=>if i=0 then X else Z)).mp hZ
  have hp := (stdListInclusion.bounded_absoluteness (nativeSpec m) (pairEnv r x)
    (fun i=>if i=0 then Z else Y)).mp hPhysical
  have henv (A B : stdCanonical.Str) :
      stdListInclusion.sImage (fun i=>if i=0 then A else B)=
      (fun i=>if i=0 then A.val else B.val) := by
    funext i; by_cases h:i=0 <;> simp [InitialEmbedding.sImage,stdListInclusion,h]
  rw [henv] at hz hp
  have hlocal : ModLocal m r X.val Z.val := by
    have hh := (modAt_general listModel m 0 1 (pairEnv r x)
      (fun i=>if i=0 then X.val else Z.val)).mpr hz
    exact (modAt_eval m 0 1 hm (pairEnv r x) (fun i=>if i=0 then X.val else Z.val)).mp hh
  exact nativeSpec_actual m hm X.val Z.val Y.val x r hr hlocal hp

end ATGPaperIIINativeOnlyStandard
#print axioms ATGPaperIIINativeOnlyStandard.nativeOnly_standard_actual
