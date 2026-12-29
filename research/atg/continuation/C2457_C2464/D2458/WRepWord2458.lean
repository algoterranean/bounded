import PaperIIForwardActual2442
import PaperIIActualTrim2442
import TupleWords
import PaperIIPCMSizeSynthesis
import BinaryPVCompare

/-! Actual native WRep → ordinary P bit/presence queries → formed
marked numerical output. Every query operates on A2430's exact total
self-delimiting tuple input, including malformed-input fallback.
Marking preserves arbitrary trailing false payload bits. -/
namespace ATG.PaperII.WRepWord2458
open ATG.C2430 ATG.C2438 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVOpenInduction ATG.BinaryPVCompare ATG.BinaryPVGrammarBits
open ATG.PaperII.ForwardStages2442 ATG.PaperII.ForwardActual2442
open ATG.PaperII.TupleNativeStages2442 ATG.PaperII.ActualTrim2442
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordCompose
open ATG.PaperII.PCMWordCompFull ATG.PaperII.PCMBooleanComp
open ATG.PaperII.ConePack ATG.PaperII.PCMSizeSynthesis
open ATG.PaperII.PCMClocked ATG.PaperII.PCMEnum
open PaperI.Native PNP.Complexity PNP.Strings PNP.Problems
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def nativeWord {n : Nat} (f : Word→Word) (x : Args n) : Word := f (inputCode x)

/-- Decode all ordinary input fields except the first (the bit index),
then frame the remaining canonical numeric fields exactly as CN input. -/
def tailFrame (n : Nat) : Word→Word :=
  packFields (List.ofFn (fun j : Fin n=>numericField (n+1) j.succ))

theorem tailFrame_rep (n : Nat) : WRep (tailFrame n) := by
  apply packFields_rep
  intro f hf
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hf
  exact numericField_rep ActualTrim2442.actual_trim_rep (n+1) j.succ

theorem tailFrame_exact (n : Nat) (w : Word) :
    tailFrame n w=inputCode (tail (tupleDecode (n+1) w)) := by
  unfold tailFrame packFields inputCode
  rw [List.map_ofFn]
  rfl

/-- Output payload is marked before treating it as a numerical field.
No information loss for arbitrary raw words ending in false. -/
def queryFrame (n : Nat) (f : Word→Word) : Word→Word :=
  packFields [numericField (n+1) 0,fun w=>mark (f (tailFrame n w))]

theorem queryFrame_rep (n : Nat) (f : Word→Word) (hf : WRep f) :
    WRep (queryFrame n f) := by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hg
  rcases hg with rfl|rfl
  · exact numericField_rep ActualTrim2442.actual_trim_rep _ _
  · exact wordComp mark _ PCMMarker.marker_rep (wordComp f _ hf (tailFrame_rep n))

theorem markNum_bits_exact (w : Word) : (markNum w).bits=mark w := by
  exact decode_canon_bits _ (PaperI.AdviceGrant.marked_canon _)

theorem queryFrame_exact (n : Nat) (f : Word→Word) (w : Word) :
    queryFrame n f w=
      inputCode (![tupleDecode (n+1) w 0,markNum (nativeWord f (tail (tupleDecode (n+1) w)))]) := by
  unfold queryFrame packFields inputCode
  simp only [List.map_cons,List.map_nil,List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one]
  rw [tailFrame_exact]
  change ConePack.encode [(tupleDecode (n+1) w 0).bits,mark (nativeWord f (tail (tupleDecode (n+1) w)))]=
    ConePack.encode [(tupleDecode (n+1) w 0).bits,(markNum (nativeWord f (tail (tupleDecode (n+1) w)))).bits]
  rw [markNum_bits_exact]

def presentTest : OpenFormula 2 :=
  .le (succ (succ (.var 0))) (len (.var 1))

def bitTest : OpenFormula 2 :=
  .and presentTest (.eq (bitT (.var 1) (.var 0)) one)

theorem presentTest_exact (j : Nat) (w : Word) :
    standardEval (![j,markNum w]) presentTest ↔ j<w.length := by
  change j+1+1≤(markNum w).size ↔ _
  rw [←Nat.size_eq_bits_len,markNum_bits_exact]
  simp [mark]
  omega

theorem bitTest_exact (j : Nat) (w : Word) :
    standardEval (![j,markNum w]) bitTest ↔ w[j]?.getD false=true := by
  change standardEval (![j,markNum w]) presentTest ∧
    evalCode bitCode ![markNum w,j]=1 ↔ _
  rw [presentTest_exact,bitCode_exact,←rawBit_numeric,markNum_bits_exact]
  unfold rawBit mark
  by_cases hj:j<w.length
  · simp [hj,List.getElem?_append_left hj]
  · have hlen:w.length≤j:=by omega
    simp [hj,List.getElem?_eq_none hlen]

/-- The actual ordinary polynomial-time decider of the output length
query, built by native formed Boolean query and actual native→ordinary
decision compiler. -/
theorem wordPresent_inP {n : Nat} (f : Word→Word) (hf : WRep f) :
    inP (tupleLang (wordPresent (nativeWord (n:=n) f))) := by
  obtain ⟨g,hg,he⟩:=native_test_rep nativeCodeRealizer_actual presentTest
  have hB:=boolComp g (queryFrame n f) hg (queryFrame_rep n f hf)
  have hP:=bool_rep_inP hB
  have hEq : tupleLang (wordPresent (nativeWord (n:=n) f)) =
      (fun w=>g (queryFrame n f w)=true) := by
    funext w
    apply propext
    rw [queryFrame_exact,he,presentTest_exact]
    rfl
  rwa [←hEq] at hP

theorem wordBit_inP {n : Nat} (f : Word→Word) (hf : WRep f) :
    inP (tupleLang (wordBit (nativeWord (n:=n) f))) := by
  obtain ⟨g,hg,he⟩:=native_test_rep nativeCodeRealizer_actual bitTest
  have hB:=boolComp g (queryFrame n f) hg (queryFrame_rep n f hf)
  have hP:=bool_rep_inP hB
  have hEq : tupleLang (wordBit (nativeWord (n:=n) f)) =
      (fun w=>g (queryFrame n f w)=true) := by
    funext w
    apply propext
    rw [queryFrame_exact,he,bitTest_exact]
    rfl
  rwa [←hEq] at hP

/-- Historical CN tuple input differs from A2438's ordinary SD tuple
only by the one terminal marker in its length accounting. -/
theorem inputCode_len : ∀ {n : Nat} (x : Args n),
    (inputCode x).length=(rawTuple x).length+1
  | 0,x=>rfl
  | n+1,x=>by
    unfold inputCode
    rw [List.ofFn_succ,ConePack.encode_cons_length]
    change 2*(x 0).bits.length+(inputCode (tail x)).length+2=_
    rw [inputCode_len (tail x)]
    change _=(encodeSD (x 0).bits (rawTuple (tail x))).length+1
    rw [encodeSD_length]
    omega

def capPoly : Nat→PNP.Complexity.Polynomial
  | 0=>[1]
  | d+1=>PNP.Complexity.Polynomial.mul [3,1] (capPoly d)

theorem capPoly_eval (d L : Nat) :
    PNP.Complexity.Polynomial.eval (capPoly d) L=(L+3)^d := by
  induction d with
  | zero=>simp [capPoly,PNP.Complexity.Polynomial.eval]
  | succ d ih=>
    rw [capPoly,PNP.Complexity.Polynomial.eval_mul,ih,pow_succ]
    simp [PNP.Complexity.Polynomial.eval]
    simp [Nat.mul_comm,Nat.add_comm]

theorem nativeWord_cap {n : Nat} (f : Word→Word) (hf : WRep f) :
    ∃ cap : PNP.Complexity.Polynomial, ∀ x : Args n,
      (nativeWord f x).length≤PNP.Complexity.Polynomial.eval cap (rawTuple x).length := by
  obtain ⟨r,hr⟩:=hf
  refine ⟨capPoly r.degree,fun x=>?_⟩
  have h:=searchValue_length r (mark (inputCode x))
  rw [hr] at h
  unfold nativeWord
  have hlen:=inputCode_len x
  simp only [clockBudget,mark,List.length_append,List.length_cons,List.length_nil] at h
  rw [capPoly_eval]
  rw [hlen] at h
  exact (Nat.le_add_right _ 1).trans (by simpa [Nat.add_assoc] using h)

/-- The actual WRep output compiles into one formed marked numeric term,
uniformly for all standard tuples, with no separate bit-query oracle. -/
theorem wrep_tuple_formed {n : Nat} (f : Word→Word) (hf : WRep f) :
    ∃ t : Term n,∀ x,evalTerm t x=markNum (f (inputCode x)) := by
  obtain ⟨cap,hcap⟩:=nativeWord_cap (n:=n) f hf
  exact tuple_word_formed (nativeWord f) (wordPresent_inP f hf) (wordBit_inP f hf) cap hcap

#print axioms tailFrame_rep
#print axioms queryFrame_rep
#print axioms presentTest_exact
#print axioms bitTest_exact
#print axioms wordPresent_inP
#print axioms wordBit_inP
#print axioms nativeWord_cap
#print axioms wrep_tuple_formed
end
end ATG.PaperII.WRepWord2458
