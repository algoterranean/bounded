import BinaryPVCompare
import BinaryPVProof
import PaperII
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace MarkedJoin2715
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVComprehension
open ATG.BinaryPVComprehensionExact ATG.BinaryPVNamedPower ATG.BinaryPVGrammarBits
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section

def markNum (a : List Bool) : Nat := decodeBits (a++[true])
def markerT {n : Nat} (a : Term n) : Term n := sh (ms a one) one

theorem mark_bits (a : List Bool) : (markNum a).bits=a++[true] := by
  exact decode_canon_bits _ (Or.inr (by simp))

theorem mark_size (a : List Bool) : (markNum a).size=a.length+1 := by
  rw [←Nat.size_eq_bits_len,mark_bits]; simp

theorem mark_exact (a : List Bool) : markNum a=decodeBits a+2^a.length := by
  simp [markNum,decode_append_bit]

theorem decode_append (a b : List Bool) :
    decodeBits (a++b)=decodeBits a+2^a.length*decodeBits b := by
  induction a with
  | nil => simp [decodeBits]
  | cons u as ih =>
    simp only [List.cons_append,decodeBits,ih,List.length_cons,pow_succ]
    ring

theorem marker_exact {n : Nat} (t : Term n) (x : Args n) :
    evalTerm (markerT t) x=2^((evalTerm t x).size-1) := by
  change 2^((msp (evalTerm t x) 1).size * (Nat.size 1))=_
  rw [Nat.size_one,Nat.mul_one]
  by_cases h : evalTerm t x=0
  · simp [h,msp]
  · rw [size_half _ h]
    simp

def concatCode : Code 2 := .compose
    (add (.var 0) (mul (predT (.var 1)) (markerT (.var 0))))

/-- Actual paid intrinsic formed word constructor for raw disjoint join
witness a ++ b ++ [false] (then the canonical high marker). -/
def joinCode : Code 2 := .compose
    (add (.var 0) (mul (add (predT (.var 1)) (markerT (.var 1))) (markerT (.var 0))))

theorem join_eval (a b : Nat) :
    evalCode joinCode ![a,b]=a+(b-1+2^(b.size-1))*2^(a.size-1) := by
  change a+(evalCode predCode (fun _=>b)+evalTerm (markerT (.var 1)) ![a,b])*
    evalTerm (markerT (.var 0)) ![a,b]=_
  rw [pred_exact,marker_exact,marker_exact]
  rfl

theorem concat_eval (a b : Nat) :
    evalCode concatCode ![a,b]=a+(b-1)*2^(a.size-1) := by
  change a+evalCode predCode (fun _=>b)*evalTerm (markerT (.var 0)) ![a,b]=_
  rw [pred_exact,marker_exact]
  rfl

theorem concat_exact (a b : List Bool) :
    evalCode concatCode ![markNum a,markNum b]=markNum (a++b) := by
  rw [concat_eval,mark_size,mark_exact a,mark_exact b,mark_exact (a++b),decode_append]
  simp only [Nat.add_sub_cancel,List.length_append,pow_add]
  have hp : 0<2^b.length := by positivity
  have hb : (decodeBits b+2^b.length-1)+1=decodeBits b+2^b.length := by omega
  calc
    decodeBits a + 2^a.length + (decodeBits b + 2^b.length - 1) * 2^a.length
      = decodeBits a + ((decodeBits b+2^b.length-1)+1)*2^a.length := by ring
    _ = _ := by rw [hb]; ring

theorem join_exact (a b : List Bool) :
    evalCode joinCode ![markNum a,markNum b]=markNum (a++b++[false]) := by
  rw [join_eval,mark_size,mark_size,mark_exact a,mark_exact b,mark_exact (a++b++[false]),decode_append_bit,decode_append]
  simp only [Nat.add_sub_cancel,List.length_append,List.length_singleton,Bool.toNat_false,Nat.zero_mul,Nat.add_zero,pow_add,pow_one]
  have hp : 0<2^b.length := by positivity
  have hb : (decodeBits b+2^b.length-1)+1=decodeBits b+2^b.length := by omega
  calc
    decodeBits a + 2^a.length + (decodeBits b + 2^b.length - 1 + 2^b.length) * 2^a.length
      = decodeBits a + ((decodeBits b+2^b.length-1)+1+2^b.length)*2^a.length := by ring
    _ = _ := by rw [hb]; ring

theorem join_bits (a b : List Bool) :
    (evalCode joinCode ![markNum a,markNum b]).bits=a++b++[false,true] := by
  rw [join_exact,mark_bits]
  simp [List.append_assoc]

/-- Actual paid raw slice with a new marker. Input order to packedCode:
carrier c (length desired raw width +1), actual source word w, offset d,
and carrier c again for p's marker test. -/
def sliceBit : Code 4 := .compose
    (chooseT (eqT (.var 0) (predSizeT (.var 3))) one
      (bitT (.var 1) (add (.var 2) (.var 0))))

def sliceCode : Code 3 := .compose
    (.app (packedCode sliceBit) ![.var 0,.var 1,.var 2,.var 0])

theorem sliceBit_exact (j w d c : Nat) :
    evalCode sliceBit ![j,w,d,c]=if j=c.size-1 then 1 else (msp w (d+j))%2 := by
  change evalCode chooseCode (fun i=>evalTerm
    (![eqT (.var 0) (predSizeT (.var 3)),one,bitT (.var 1) (add (.var 2) (.var 0))] i) ![j,w,d,c]) = _
  rw [eval_vec3]
  have he : evalTerm (eqT (.var 0) (predSizeT (.var 3))) ![j,w,d,c] =
      evalCode eqCode ![j,evalCode predSizeCode (fun _=>c)] := by
    change evalCode eqCode (fun i=>evalTerm (![.var 0,predSizeT (.var 3)] i) ![j,w,d,c]) = _
    rw [eval_vec2]; rfl
  have hb : evalTerm (bitT (.var 1) (add (.var 2) (.var 0))) ![j,w,d,c] =
      evalCode bitCode ![w,d+j] := by
    change evalCode bitCode (fun i=>evalTerm (![.var 1,add (.var 2) (.var 0)] i) ![j,w,d,c]) = _
    rw [eval_vec2]; rfl
  rw [he,hb,choose_exact,eq_exact,predSize_exact,bitCode_exact]
  change (if (if j=c.size-1 then 1 else 0)=0 then _ else 1)=_
  split <;> simp_all

theorem sliceBit_bound (w d c : Nat) (j : Nat) :
    evalCode sliceBit (push j ![w,d,c])≤1 := by
  have h:push j ![w,d,c]=(![j,w,d,c] : Args 4):=rfl
  rw [h,sliceBit_exact]
  split <;> omega

theorem sliceCode_eval (c w d : Nat) :
    evalCode sliceCode ![c,w,d]=
      decodeBits (List.ofFn fun j : Fin c.size => decide (evalCode sliceBit (push j.val ![w,d,c])=1)) := by
  change evalCode (packedCode sliceBit) (fun i=>evalTerm (![.var 0,.var 1,.var 2,.var 0] i) ![c,w,d])=_
  have he : (fun i=>evalTerm (![.var 0,.var 1,.var 2,.var 0] i) ![c,w,d])=push c ![w,d,c] := by
    funext i; fin_cases i <;> rfl
  rw [he,packed_exact _ _ (sliceBit_bound _ _ _),packed_list _ _ (sliceBit_bound _ _ _)]

/-- Length/bit equality to physically supplied raw source slice; only
inputs with the requested existing range are needed for witness transport. -/
theorem sliceCode_exact (carrier src : List Bool) (d : Nat)
    (h : d+carrier.length≤src.length) :
    evalCode sliceCode ![markNum carrier,markNum src,d]=markNum ((src.drop d).take carrier.length) := by
  rw [sliceCode_eval,mark_size]
  unfold markNum
  congr 1
  apply List.ext_getElem
  · simp [List.length_take,List.length_drop]
    omega
  · intro j hj hj'
    simp only [List.getElem_ofFn]
    change decide (evalCode sliceBit ![j,markNum src,d,markNum carrier]=1)=_
    rw [sliceBit_exact,mark_size]
    simp only [Nat.add_sub_cancel]
    by_cases he:j=carrier.length
    · have htake : ((src.drop d).take carrier.length).length=carrier.length := by
        simp [List.length_take,List.length_drop]; omega
      simp only [he,if_pos,decide_true]
      rw [List.getElem_append_right (by omega)]
      simp [htake]
    · have hjc:j<carrier.length := by simp at hj; omega
      have hdj:d+j<src.length := by omega
      have htake : j<((src.drop d).take carrier.length).length := by
        simp [List.length_take,List.length_drop]; omega
      rw [if_neg he,List.getElem_append_left htake,List.getElem_take,List.getElem_drop]
      have hv : (msp (markNum src) (d+j))%2=1 ↔ src[d+j]'hdj=true := by
        rw [←rawBit_numeric,mark_bits]
        unfold rawBit
        simp [List.getElem?_append_left hdj,List.getElem?_eq_getElem hdj]
      cases hx:src[d+j] <;> simp_all

#print axioms marker_exact
#print axioms concat_exact
#print axioms join_exact
#print axioms join_bits
#print axioms sliceBit_exact
#print axioms sliceCode_eval
#print axioms sliceCode_exact
end
end MarkedJoin2715
