import PaperIIPCMReverseWord
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRankWord
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal
open PCMRecordHeadStep PCMRecordSlices PCMPermitTableAlgebra PCMTraceDims PCMConditionalWord PCMEnum
theorem beValue_append (a b:Word):beValue (a++b)=beValue a*2^b.length+beValue b:=by
  induction a with
  | nil=>simp [beValue]
  | cons x a ih=>
    simp only [List.cons_append,beValue,List.length_append,ih,Nat.pow_add,Nat.add_mul]
    ring

theorem beValue_zeros (n:Nat):beValue (List.replicate n false)=0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [List.replicate_succ,beValue,bitNat,ih]

theorem ordinal_binary (w:Word):beValue (true::w.reverse)=wordCode w+1:=by
  induction w with
  | nil=>decide
  | cons b w ih=>
    have h:(true::(b::w).reverse)=(true::w.reverse)++[b]:=by simp
    rw [h,beValue_append,ih]
    cases b <;> simp [wordCode,beValue,bitNat] <;> omega

/-- Positive i's real binary digits from the original ordinal enumeration,
then physical reverse. Zero is separately encoded as zero padding. -/
def digits (w:Word):Word:=if eqConst [] w then [] else [true]++reverseWord (wordAt (predWord w).length)
theorem digits_rep (K:PTable):WRep digits := by
  have hw:WRep (fun w=>wordAt (predWord w).length):=
    PCMWordCompFull.wordComp (fun w=>wordAt w.length) predWord PCMOrdinalFull.wordAt_rep predWord_rep
  have hrev:WRep (fun w=>reverseWord (wordAt (predWord w).length)):=
    PCMWordCompFull.wordComp reverseWord (fun w=>wordAt (predWord w).length) (reverseWord_rep K) hw
  have hcat:WRep (fun w=>[true]++reverseWord (wordAt (predWord w).length)):=
    ProducerClockFields.append_rep (fun _=>[true]) (fun w=>reverseWord (wordAt (predWord w).length)) (ProducerBasic.const_rep [true]) hrev
  exact ifWord_rep (eqConst []) (fun _=>[]) (fun w=>[true]++reverseWord (wordAt (predWord w).length))
    (eqConst_rep []) (ProducerBasic.const_rep []) hcat
theorem digits_value (w:Word):beValue (digits w)=w.length:=by
  cases w with
  | nil=>rfl
  | cons b w=>
    simp [digits,eqConst,predWord_tail,reverseWord_exact,ordinal_binary,wordAt_inverse]

/-- This is fixed-width big-endian padding of the actual binary digits. -/
def padded (w:Word):Word:=
  let ds:=digits (left w)
  List.replicate ((right w).length-ds.length) false++ds

def padding (w:Word):Word:=List.replicate ((dropBy (fun w=>digits (left w)) right w).length) false

theorem padded_rep (K:PTable):WRep padded:=by
  have hd:=PCMWordCompFull.wordComp digits left (digits_rep K) PCMLeft.left_rep
  have hr:=dropBy_rep (fun w=>digits (left w)) right hd PCMRight.right_rep
  have hz:=PCMWordCompFull.wordComp (fun w=>List.replicate w.length false) (dropBy (fun w=>digits (left w)) right) ProducerClockFields.zeros_rep hr
  have hh:=ProducerClockFields.append_rep padding (fun w=>digits (left w)) hz hd
  have he:(fun w=>padding w++digits (left w))=padded:=by
    funext w
    unfold padded padding
    dsimp only
    by_cases h:(digits (left w)).length≤(right w).length
    · rw [dropBy_exact _ _ _ h,List.length_drop]
    · have he:(dropBy (fun w=>digits (left w)) right w)=[]:=by
        unfold dropBy splitRaw
        rw [PCMRight.right_semantics,(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
        simp [h]
      rw [he,List.length_nil,List.replicate_zero,List.nil_append,show (right w).length-(digits (left w)).length=0 by omega]
      rfl
  rwa [he] at hh

theorem digits_length_le (w:Word) (b:Nat) (h:w.length<2^b):(digits w).length≤b:=by
  cases w with
  | nil=>simp [digits,eqConst]
  | cons a w=>
    have hl:2^(wordAt w.length).length≤w.length+1:=by
      simpa [wordAt_inverse] using ordinal_lower (wordAt w.length)
    have h2:w.length+1<2^b:=by simpa using h
    have he:(wordAt w.length).length<b:=by
      by_contra h'
      have hm:2^b≤2^(wordAt w.length).length:=Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [digits,eqConst,predWord_tail,reverseWord_exact];omega

theorem padded_exact_value (u v:Word) (h:u.length<2^v.length):
    (padded (pairRaw u v)).length=v.length ∧ beValue (padded (pairRaw u v))=u.length:=by
  have hl:=digits_length_le u v.length h
  have he:padded (pairRaw u v)=List.replicate (v.length-(digits u).length) false++digits u:=by
    unfold padded
    rw [left_pair,right_pair]
  rw [he]
  constructor
  · rw [List.length_append,List.length_replicate];omega
  · simp [beValue_append,beValue_zeros,digits_value]

theorem value_injective_equal_width (a b:Word) (hl:a.length=b.length)
    (hv:beValue a=beValue b):a=b:=by
  induction a generalizing b with
  | nil=>exact (List.length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons x a ih=>
    cases b with
    | nil=>simp at hl
    | cons y b=>
      have he:a.length=b.length:=by simpa using hl
      have ha:=beValue_bound a
      have hb:=beValue_bound b
      rw [he] at ha
      cases x <;> cases y <;> simp [beValue,bitNat,he] at hv ⊢
      · exact ih _ he hv
      · omega
      · omega
      · exact ih _ he (by omega)

theorem padded_beBits (u v:Word) (h:u.length<2^v.length):
    padded (pairRaw u v)=beBits v.length u.length:=by
  obtain ⟨hl,hv⟩:=padded_exact_value u v h
  apply value_injective_equal_width
  · simpa [beBits_length] using hl
  · rw [hv,beBits_value _ _ h]

#print axioms beValue_append
#print axioms beValue_zeros
#print axioms ordinal_binary
#print axioms digits_rep
#print axioms digits_value
#print axioms padded_rep
#print axioms padded_exact_value
#print axioms digits_length_le
#print axioms value_injective_equal_width
#print axioms padded_beBits
end ATG.PaperII.PCMRankWord
