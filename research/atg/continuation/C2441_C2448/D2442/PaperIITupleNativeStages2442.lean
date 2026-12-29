import PaperIIStrictSDNative2434
import PaperIIFormedCheckSyntax2434
import PaperIITupleCert2434
import PaperIIConventionalSDWords
import PaperIIPCMRecordCompose
import PaperIIPCMConditionalWord
import PaperIIBinaryCNBase1071

/-! Actual native parser for every fixed self-delimiting tuple view.
The only local input is the standard canonicalizer WRep trim; the
archived reverse/trim module supplies it in final assembly.
Malformed tuple fields follow the exact zero fallback in A2430, and
noncanonical numeric payloads are canonicalized before CN evaluation. -/
namespace ATG.PaperII.TupleNativeStages2442
open ATG.C2430 ATG.PaperII.TupleCert2434 ATG.PaperII.FormedBound2434
open ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.PaperII.StrictSDNative2434 ATG.PaperII.FormedCheckSyntax2434
open ATG.PaperII.ConventionalSDWords
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMWordCompFull
open ATG.PaperII.PCMRecordCompose
open ATG.PaperII.BinaryCNBase1071 ATG.PaperII.ConePack
open ATG.GrammarVPVSorted
open PaperI.Native PNP.Complexity PNP.Strings
noncomputable section
open ATG.CanonicalStrings
set_option maxHeartbeats 1000000

def sel (p : Word→Bool) (f g : Word→Word) : Word→Word := fun w=>if p w then f w else g w
theorem sel_rep (p : Word→Bool) (f g : Word→Word) (hp : BRep p) (hf : WRep f) (hg : WRep g) :
    WRep (sel p f g) := PCMConditionalWord.ifWord_rep p f g hp hf hg

def numericField (n : Nat) (j : Fin n) (w : Word) : Word :=
  (tupleDecode n w j).bits

theorem numericField_rep (trim_rep : WRep trim) :
    ∀ n (j : Fin n), WRep (numericField n j)
  | 0,j => Fin.elim0 j
  | n+1,j => by
    cases j using Fin.cases with
    | zero =>
      have h := sel_rep (fun w=>(parseSD w).isSome) (fun w=>trim (bits false 0 w))
        (fun _=>[]) strict_valid_rep (wordComp _ _ trim_rep (bits_rep false))
        (ProducerBasic.const_rep [])
      have he : sel (fun w=>(parseSD w).isSome) (fun w=>trim (bits false 0 w)) (fun _=>[]) =
          numericField (n+1) 0 := by
        funext w
        cases hp:parseSD w with
        | none => simp [sel,numericField,tupleDecode,hp,Nat.zero_bits]
        | some ab =>
          obtain ⟨a,b⟩:=ab
          rw [sel,hp,Option.isSome_some,if_pos rfl,(parsed_bits _ _ _ hp).1]
          change ATG.CanonicalStrings.trim a=(tupleDecode (n+1) w 0).bits
          rw [tupleDecode,hp]
          exact (decode_bits_trim a).symm
      rwa [he] at h
    | succ j =>
      have h := sel_rep (fun w=>(parseSD w).isSome) (fun w=>numericField n j (bits true 0 w))
        (fun _=>[]) strict_valid_rep (wordComp _ _ (numericField_rep trim_rep n j) (bits_rep true))
        (ProducerBasic.const_rep [])
      have he : sel (fun w=>(parseSD w).isSome) (fun w=>numericField n j (bits true 0 w)) (fun _=>[]) =
          numericField (n+1) j.succ := by
        funext w
        cases hp:parseSD w with
        | none=>simp [sel,numericField,tupleDecode,hp,Nat.zero_bits]
        | some ab =>
          obtain ⟨a,b⟩:=ab
          rw [sel,hp,Option.isSome_some,if_pos rfl,(parsed_bits _ _ _ hp).2]
          simp [numericField,tupleDecode,hp,push]
      rwa [he] at h

def certField (n : Nat) (j : Fin (n+1)) (w : Word) : Word :=
  Fin.cases (trim (bits true 0 w)) (fun k=>numericField n k (bits false 0 w)) j

theorem certField_rep (trim_rep : WRep trim) (n : Nat) (j : Fin (n+1)) : WRep (certField n j) := by
  cases j using Fin.cases with
  | zero => exact wordComp trim (bits true 0) trim_rep (bits_rep true)
  | succ j => exact wordComp (numericField n j) (bits false 0) (numericField_rep trim_rep n j) (bits_rep false)

def nativeInput (n : Nat) : Word→Word :=
  packFields (List.ofFn (certField n))

theorem nativeInput_rep (trim_rep : WRep trim) (n : Nat) : WRep (nativeInput n) := by
  apply packFields_rep
  intro f hf
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hf
  exact certField_rep trim_rep n i

theorem nativeInput_exact (n : Nat) (w cert : Word) :
    nativeInput n (encodeSD w cert)=
      encode (List.ofFn (fun j=>((push (decodeBits cert) (tupleDecode n w)) j).bits)) := by
  unfold nativeInput packFields
  congr 1
  simp only [List.map_ofFn]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero =>
    change trim (bits true 0 (encodeSD w cert))=(decodeBits cert).bits
    rw [encode_bits,if_pos rfl,decode_bits_trim]
  | succ j =>
    change numericField n j (bits false 0 (encodeSD w cert))=(tupleDecode n w j).bits
    rw [encode_bits]
    rfl

#print axioms parsed_bits
#print axioms numericField_rep
#print axioms certField_rep
#print axioms nativeInput_rep
#print axioms nativeInput_exact
end
end ATG.PaperII.TupleNativeStages2442
