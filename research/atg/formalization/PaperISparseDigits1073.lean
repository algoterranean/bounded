import PaperISparseLongScan1072
import BinaryPVNamedPowerExact

namespace PaperI.SparseDigits1073
open PaperI.Native PaperI.SparseCounterCarry1072 PaperI.SparseAmortization1072
open PaperI.NativeSATEnumeration
open ATG.BinaryPVCut ATG.CanonicalStrings ATG.BinaryPVNamedPowerExact

theorem val_decode (a:Bits):bitsValue a=decodeBits a:=by
  induction a with
  | nil=>rfl
  | cons b a ih=>cases b <;>simp [bitsValue,decodeBits,bitNat,ih] <;>omega

theorem grow_canon (a:Bits)(h:Canon a):Canon (grow a):=by
  induction a with
  | nil=>simp [grow,Canon]
  | cons b a ih=>
    cases a with
    | nil=>have hb:b=true:=by simpa [Canon] using h
           subst b
           simp [grow,Canon]
    | cons c r=>
      have hc:Canon (c::r):=by simpa [Canon] using h
      cases b with
      | false=>simpa [grow,Canon] using hc
      | true=>
        have hg:=ih hc
        have hn:grow (c::r)≠[]:=by cases c <;>simp [grow]
        cases he:grow (c::r) with
        | nil=>contradiction
        | cons d t=>simpa [grow,he,Canon] using hg

theorem counter_canon (m:Nat):Canon (counter initialDigits m):=by
  induction m with
  | zero=>simp [counter,initialDigits,Canon]
  | succ m ih=>exact grow_canon _ ih

theorem counter_bits (m:Nat):(16+m).bits=counter initialDigits m:=by
  have h:=counter_value initialDigits m
  rw [initial_value,val_decode] at h
  rw [←h,decode_canon_bits _ (counter_canon m)]

theorem first_one (a:Bits)(h:0<bitsValue a):
    ∃ k r,a=List.replicate k false++true::r:=by
  induction a with
  | nil=>simp [bitsValue] at h
  | cons b a ih=>
    cases b with
    | true=>exact ⟨0,a,rfl⟩
    | false=>
      have ha:0<bitsValue a:=by simp [bitsValue,bitNat] at h;omega
      obtain ⟨k,r,he⟩:=ih ha
      exact ⟨k+1,r,by rw [List.replicate_succ,he];rfl⟩

theorem zeros_value (k:Nat)(a:Bits):bitsValue (List.replicate k false++a)=2^k*bitsValue a:=by
  induction k with
  | zero=>simp
  | succ k ih=>simp [List.replicate_succ,bitsValue,bitNat,ih,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem first_one_bound (k J:Nat)(r:Bits)(h:bitsValue (List.replicate k false++true::r)≤2^(J+2)):k≤J+2:=by
  rw [zeros_value] at h
  have hp:1≤bitsValue (true::r):=by simp [bitsValue,bitNat]
  have hle:2^k≤2^(J+2):=Nat.le_trans (Nat.le_mul_of_pos_right _ hp) h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hle

theorem pow_iff_first_one (n k:Nat)(r:Bits)(he:n.bits=List.replicate k false++true::r):
    (∃ h,n=2^h)↔r=[]:=by
  constructor
  · rintro ⟨j,rfl⟩
    rw [power_bits] at he
    have hv:=congrArg bitsValue he
    rw [zeros_value,zeros_value] at hv
    have hmod:bitsValue (true::r)%2=1:=by simp [bitsValue,bitNat]
    have hkj:k=j:=by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hh|hh
      · have hp:2^j=2^k*2^(j-k):=by rw [←pow_add];congr 1;omega
        have hl:bitsValue (true::[]) = 1:=rfl
        rw [hl,hp,Nat.mul_one] at hv
        have hv':2^(j-k)=bitsValue (true::r):=Nat.eq_of_mul_eq_mul_left (by positivity) hv
        have h2:2^(j-k)%2=0:=by rw [show j-k=(j-k-1)+1 by omega,pow_succ];simp
        rw [hv'] at h2;omega
      · have hl:bitsValue (true::[]) = 1:=rfl
        rw [hl,Nat.mul_one] at hv
        have hlt:2^j<2^k:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr hh
        have hpos:1≤bitsValue (true::r):=by simp [bitsValue,bitNat]
        have hle:=Nat.le_mul_of_pos_right (2^k) hpos
        omega
    subst j
    have hl : k+1=k+(r.length+1):=by simpa using congrArg List.length he
    exact List.length_eq_zero_iff.mp (by omega)
  · intro hr
    subst r
    refine ⟨k,?_⟩
    rw [←decode_bits n,he,decode_zero_mark]

#print axioms val_decode
#print axioms grow_canon
#print axioms counter_canon
#print axioms counter_bits
#print axioms first_one
#print axioms zeros_value
#print axioms first_one_bound
#print axioms pow_iff_first_one
end PaperI.SparseDigits1073
