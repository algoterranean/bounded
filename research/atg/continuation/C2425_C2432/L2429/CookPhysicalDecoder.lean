import HistoricalCookCNF
import StrictWidth
import PaperIIPCMTraceDimArithmetic
import PaperIISourceNativeTrim
import PaperIIBinaryCarrier1071
import BinaryPVComprehensionExact
import PaperIISourceNativeClosure

/-! The literal decoder can be made an actual ordinary native word routine.
Given a represented unary certificate width and an accepted assignment,
remove the chart bit, take the genuine certificate substring, then trim
trailing zero padding (binary, little endian). Only existing physical
word composition and splitters are used. -/
namespace ATG.PaperII.CookPhysicalDecoder2429
open ATG.PaperII ATG.PaperII.HistoricalCook2429 PaperI.Native
open PCMKernelClosure PCMRecordSlices PCMWordCompFull SourceNativeTrim
open ATG.PaperII.SourceModel SaturatedSourceHull SourceNativeClosure
open ATG.PaperII.BinaryCarrier1071
open ATG.CanonicalStrings ATG.BinaryPVCut ATG.BinaryPVComprehensionExact
open ATG.PaperII.StrictWidth2429 PCMTraceDims

/-- Every syntax-generated unary polynomial clock is an actual WRep
word routine, not an assumption about numerical size. -/
def polyWord (p : PolyExpr) (w : Word) : Word :=
  List.replicate (p.eval w.length) true

theorem polyWord_rep (p : PolyExpr) : WRep (polyWord p) := by
  induction p with
  | constant c => exact ProducerBasic.const_rep _
  | input => exact ProducerBasic.unary_rep
  | add p q hp hq =>
    have h := addWord_rep (polyWord p) (polyWord q) hp hq
    have he : addWord (polyWord p) (polyWord q) = polyWord (.add p q) := by
      funext w
      simp [polyWord,PolyExpr.eval,addWord,unaryOf,List.replicate_add]
    rw [he] at h
    exact h
  | mul p q hp hq =>
    have h := mulWord_rep (polyWord p) (polyWord q) hp hq
    have he : mulWord (polyWord p) (polyWord q) = polyWord (.mul p q) := by
      funext w
      unfold mulWord unaryOf PCMUnaryProduct.unaryProduct
      rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
      simp [polyWord,PolyExpr.eval]
    rw [he] at h
    exact h

def subword (w : Word) : Word :=
  dropBy (fun _ => [true]) right w

theorem subword_rep : WRep subword :=
  dropBy_rep _ _ (ProducerBasic.const_rep _) PCMRight.right_rep

def decodedRaw (w : Word) : Word :=
  trimNative (takeBy left subword w)

theorem decodedRaw_rep : WRep decodedRaw :=
  wordComp _ _ trimNative_rep (takeBy_rep _ _ PCMLeft.left_rep subword_rep)

theorem decodedRaw_exact (d : Nat) (a : Word) (hd : d+1 ≤ a.length) :
    decodedRaw (pairRaw (List.replicate d true) a) = trim (witnessSlice d a) := by
  have hdrop : subword (pairRaw (List.replicate d true) a) = a.drop 1 := by
    unfold subword
    rw [dropBy_exact _ _ _ (by rw [right_pair];simp;omega),right_pair]
    rfl
  unfold decodedRaw
  rw [trimNative_exact,takeBy_exact _ _ _ (by rw [left_pair,hdrop];simp;omega),
    left_pair,hdrop]
  simp [witnessSlice]

/-- Closure of the original represented source family supplies a represented
    decoded number; selection of arbitrary ambient witnesses is not used. -/
theorem represented_decode (U : Large Bits) (g : Nat → SourceModel.Routine) (hg : Covers g)
    (D : Bits → Nat) (a : Bits → Word)
    (hD : Represented U g (fun x => List.replicate (D x) true))
    (ha : Represented U g a)
    (hbound : U.mem (fun x => D x+1 ≤ (a x).length)) :
    BinaryCarrier1071.BRep U g (fun x => decodeBits (witnessSlice (D x) (a x))) := by
  have hR := binary_closed U g hg decodedRaw decodedRaw_rep _ _ hD ha
  change Represented U g (fun x => (decodeBits (witnessSlice (D x) (a x))).bits)
  apply rep_saturate U g hR
  apply U.mono _ hbound
  intro x hx
  rw [decodedRaw_exact _ _ hx,←decode_trim]
  exact decode_canon_bits _ (trim_canon _)

#print axioms polyWord_rep
#print axioms subword_rep
#print axioms decodedRaw_rep
#print axioms decodedRaw_exact
#print axioms represented_decode
end ATG.PaperII.CookPhysicalDecoder2429
