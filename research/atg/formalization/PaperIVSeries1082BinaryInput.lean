import PaperIVSeries1082BinaryFormula

namespace ATG.PaperIVSeries1082
open PaperI.NativeFormula PaperI.Native
noncomputable section
set_option maxHeartbeats 1000000

theorem binPrefix_bound (X : List Bool) (l : Nat) : binPrefix X l<2^l := by
  induction l with
  | zero=>simp [binPrefix]
  | succ l ih=>
    rw [binPrefix,pow_succ]
    split <;> omega

theorem binPrefix_append (X Y : List Bool) (i : Nat) (hi:i≤X.length) :
    binPrefix (X++Y) i=binPrefix X i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [binPrefix,binPrefix,ih (by omega)]
    have hh : bitAt (X++Y) i↔bitAt X i := by
      unfold bitAt
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]
      rfl
    by_cases h:bitAt X i
    · rw [if_pos (hh.mpr h),if_pos h]
    · rw [if_neg (fun hh' => h (hh.mp hh')),if_neg h]

def msbWord : Nat→Nat→List Bool
  | 0,_=>[]
  | l+1,n=>msbWord l (n/2)++[n%2==1]

theorem msbWord_length (l n : Nat) : (msbWord l n).length=l := by
  induction l generalizing n with
  | zero=>rfl
  | succ l ih=>simp [msbWord,ih]

theorem msbWord_decode (l n : Nat) (h:n<2^l) : binPrefix (msbWord l n) l=n := by
  induction l generalizing n with
  | zero=>
    simp at h
    have hz:n=0:=by omega
    rw [hz];rfl
  | succ l ih=>
    rw [pow_succ] at h
    rw [msbWord,binPrefix,binPrefix_append _ _ _ (by rw [msbWord_length])]
    rw [ih (n/2) (by omega)]
    have hh : bitAt (msbWord l (n/2)++[n%2==1]) l↔n%2=1 := by
      unfold bitAt
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [msbWord_length]),
        msbWord_length,Nat.sub_self]
      simp
    by_cases h0:n%2=1
    · rw [if_pos (hh.mpr h0)]
      omega
    · rw [if_neg (fun ha=>h0 (hh.mp ha))]
      omega

theorem marked_msbWord_decode (l n : Nat) (h:n<2^l) :
    binPrefix (mark (msbWord l n)) l=n := by
  unfold mark
  rw [binPrefix_append _ _ _ (by rw [msbWord_length])]
  exact msbWord_decode l n h

theorem every_index_binary (n : Nat) : ∃ l X, X.length=l+1 ∧ bitAt X l ∧ binPrefix X l=n := by
  let l:=Nat.size n
  refine ⟨l,mark (msbWord l n),?_,?_,marked_msbWord_decode _ _ (Nat.lt_size_self _)⟩
  · simp [mark,msbWord_length]
  · simp [mark,bitAt,msbWord_length,List.getD_eq_getElem?_getD,List.getElem?_append_right]

end
end ATG.PaperIVSeries1082
