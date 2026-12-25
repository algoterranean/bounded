import PaperIIPCMNativeUnpair1065
import PaperIISourceNativeBounded
set_option maxHeartbeats 500000
namespace ATG.PaperII.ControllerUnaryDivision
open PaperI.Native PCMKernelClosure PCMRecordFields PCMWordCompFull
open PCMTraceDims PCMRecordSlices PCMRecordLengthOrder SourceNativeBounded
open PCMRecordHeadStep
open PCMNativeUnpair1065 (less less_rep less_exact)
open CanonicalClockNative (U)
open ATG.GrammarVPVSchemes
noncomputable section

def candidateSucc (w:Word):Word:=left w++[true]
theorem candidateSucc_rep:WRep candidateSucc:=
  ProducerClockFields.append_rep left (fun _=>[true]) PCMLeft.left_rep (ProducerBasic.const_rep _)
def dividend (w:Word):Word:=left (right w)
theorem dividend_rep:WRep dividend:=wordComp left right PCMLeft.left_rep PCMRight.right_rep
def divisor (w:Word):Word:=right (right w)
theorem divisor_rep:WRep divisor:=wordComp right right PCMRight.right_rep PCMRight.right_rep
def product (w:Word):Word:=mulWord candidateSucc divisor w
theorem product_rep:WRep product:=mulWord_rep _ _ candidateSucc_rep divisor_rep
def passes (w:Word):Bool:=less dividend product w
theorem passes_rep:BRep passes:=less_rep _ _ dividend_rep product_rep
def quotient (w:Word):Word:=boundedLeast passes candidateSucc id w
theorem quotient_rep:WRep quotient:=boundedLeast_rep _ _ _ passes_rep candidateSucc_rep PCMIdentity.identity_rep

theorem passes_exact (N d i:Nat):
    passes (pairRaw (U i) (pairRaw (U N) (U d)))=true ↔ N<(i+1)*d :=by
  rw [passes,less_exact,product,mulWord_len]
  simp [dividend,candidateSucc,divisor,left_pair,right_pair,U]

theorem least_div (N d:Nat) (hd:0<d):
    least (N+1) (fun i=>N<(i+1)*d)=N/d :=by
  let p:=fun i:Nat=>N<(i+1)*d
  let j:=least (N+1) p
  let k:=N/d
  have hk:k≤N:=Nat.div_le_self _ _
  have he : ∀ i, p i ↔ k ≤ i := by
    intro i
    change N < (i+1)*d ↔ N/d ≤ i
    exact (Nat.div_lt_iff_lt_mul hd).symm.trans (show N/d < i+1 ↔ N/d ≤ i by omega)
  have hj:j≤N+1:=least_le _ _
  have hP:p k:=(he k).mpr (by omega)
  have hjk:j≤k:=by
    by_contra h
    exact ((least_spec (N+1) p k).2.2 (by omega)) hP
  have hj':j<N+1:=by omega
  have hp:p j:=(least_spec (N+1) p k).2.1 hj'
  have hkj:k≤j:=(he j).mp hp
  change j=k
  omega

theorem quotient_exact (N d:Nat) (hd:0<d):quotient (pairRaw (U N) (U d))=U (N/d) :=by
  rw [quotient,boundedLeast_exact]
  simp only [candidateSucc,left_pair,List.length_append,U,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,id_eq]
  congr 1
  rw [←least_div N d hd]
  congr 2
  funext i
  apply propext
  exact passes_exact N d i

def multiple (w:Word):Word:=mulWord quotient right w
theorem multiple_rep:WRep multiple:=mulWord_rep _ _ quotient_rep PCMRight.right_rep
def remainder (w:Word):Word:=dropBy multiple left w
theorem remainder_rep:WRep remainder:=dropBy_rep _ _ multiple_rep PCMLeft.left_rep
theorem remainder_exact (N d:Nat) (hd:0<d):remainder (pairRaw (U N) (U d))=U (N%d) :=by
  have hm:(multiple (pairRaw (U N) (U d))).length=N/d*d:=by
    rw [multiple,mulWord_len,quotient_exact _ _ hd,right_pair]
    simp [U]
  have hle:N/d*d≤N:=Nat.div_mul_le_self _ _
  rw [remainder,dropBy_exact _ _ _ (by rw [hm,left_pair];simpa [U] using hle),hm,left_pair]
  simp [U,List.drop_replicate,Nat.mod_eq_sub_div_mul]

def divConst (d:Nat) (w:Word):Word:=quotient (pairRaw (U w.length) (U d))
def modConst (d:Nat) (w:Word):Word:=remainder (pairRaw (U w.length) (U d))
theorem divConst_rep (d:Nat):WRep (divConst d):=
  wordComp quotient _ quotient_rep (PCMPairFull.pair _ _ ProducerBasic.unary_rep (ProducerBasic.const_rep _))
theorem modConst_rep (d:Nat):WRep (modConst d):=
  wordComp remainder _ remainder_rep (PCMPairFull.pair _ _ ProducerBasic.unary_rep (ProducerBasic.const_rep _))
theorem divConst_exact (d:Nat) (w:Word) (hd:0<d):divConst d w=U (w.length/d):=quotient_exact _ _ hd
theorem modConst_exact (d:Nat) (w:Word) (hd:0<d):modConst d w=U (w.length%d):=remainder_exact _ _ hd

#print axioms quotient_rep
#print axioms least_div
#print axioms quotient_exact
#print axioms remainder_rep
#print axioms remainder_exact
#print axioms divConst_rep
#print axioms modConst_rep
#print axioms divConst_exact
#print axioms modConst_exact
end
end ATG.PaperII.ControllerUnaryDivision
