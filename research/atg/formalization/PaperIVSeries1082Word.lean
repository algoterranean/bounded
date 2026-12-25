import PaperIVSeries1081Independence
import BinaryPVCut
import Mathlib.Data.Nat.Bitwise
namespace ATG.PaperIVSeries1082.Word
open ATG.BinaryPVCut

/-- Actual little-endian fixed-width binary string, with zero padding.
The size parameter is a represented bit length, not the numeric value. -/
def word : Nat → Nat → List Bool
  | 0,_ => []
  | k+1,x => (decide (x%2=1))::word k (x/2)

theorem word_length (k x : Nat) : (word k x).length=k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [word,ih]

theorem bool_mod_two (x : Nat) : (decide (x%2=1)).toNat=x%2 := by
  by_cases h : x%2=1 <;> simp [h]
  omega

theorem decode_word (k x : Nat) : decodeBits (word k x)=x%2^k := by
  induction k generalizing x with
  | zero => simp [word,decodeBits,Nat.mod_one]
  | succ k ih =>
    rw [word,decodeBits,ih,bool_mod_two,pow_succ]
    rw [Nat.mul_comm (2^k) 2,Nat.mod_mul]
    omega

theorem decode_word_exact (k x : Nat) (h:x<2^k) : decodeBits (word k x)=x := by
  rw [decode_word,Nat.mod_eq_of_lt h]

theorem word_read (k x i : Nat) (hi:i<k) :
    (word k x).getD i false = x.testBit i := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [word,Nat.testBit_zero]
    | succ i => simpa [word,Nat.testBit_succ] using ih (x/2) i (by omega)

theorem word_bound (w : List Bool) : decodeBits w<2^w.length := by
  induction w with
  | nil => simp [decodeBits]
  | cons b w ih =>
    simp only [decodeBits,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

theorem repack_exact (w : List Bool) : word w.length (decodeBits w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,word,decodeBits]
    have h : (2*decodeBits w+b.toNat)/2=decodeBits w := by cases b <;> simp <;> omega
    rw [h,ih]
    congr
    cases b <;> simp

theorem word_injective_on (k x y : Nat) (hx:x<2^k) (hy:y<2^k) :
    word k x=word k y ↔ x=y := by
  constructor
  · intro h
    have h' := congrArg decodeBits h
    rwa [decode_word_exact _ _ hx,decode_word_exact _ _ hy] at h'
  · rintro rfl; rfl

/-- Flat marked array of equally wide actual binary words. -/
def packing (k : Nat) (xs : List Nat) : List Bool :=
  (xs.flatMap (word k)) ++ [true]

theorem packing_length (k : Nat) (xs : List Nat) :
    (packing k xs).length=xs.length*k+1 := by
  induction xs with
  | nil => simp [packing]
  | cons x xs ih =>
    simp only [packing,List.flatMap_cons,List.length_append,word_length,List.length_cons]
    simp only [packing,List.length_append] at ih
    simp at ih ⊢
    rw [Nat.add_mul]
    omega

theorem packing_marker (k : Nat) (xs : List Nat) :
    (packing k xs).getD (xs.length*k) false=true := by
  have hm : (xs.flatMap (word k)).length=xs.length*k := by
    have h := packing_length k xs
    simpa only [packing,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using h
  unfold packing
  rw [←hm]
  simp [List.getD,List.getElem?_append_right]

theorem packing_read (k : Nat) (xs : List Nat) (i j : Nat)
    (hi:i<xs.length) (hj:j<k) :
    (packing k xs).getD (i*k+j) false=(xs.getD i 0).testBit j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    unfold packing
    simp only [List.flatMap_cons,List.append_assoc]
    cases i with
    | zero =>
      have hlen : j<(word k x).length := by rwa [word_length]
      simp only [Nat.zero_mul,Nat.zero_add,List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ hlen]
      exact word_read k x j hj
    | succ i =>
      have hix : i<xs.length := by simpa using hi
      rw [Nat.succ_mul,show i*k+k+j=k+(i*k+j) by omega]
      rw [List.getD_append_right _ _ _ _ (by rw [word_length]; omega)]
      rw [word_length,Nat.add_sub_cancel_left,List.getD_cons_succ]
      exact ih i hix

theorem packing_canon (k : Nat) (xs : List Nat) : ATG.CanonicalStrings.Canon (packing k xs) := by
  right
  unfold packing
  simp

/-- Read exactly a whole field from an actual packed bit string; no
exponential unary lookup is used. -/
def slice (k i : Nat) (W : List Bool) : List Bool :=
  List.ofFn fun j : Fin k => W.getD (i*k+j.val) false

theorem slice_length (k i : Nat) (W : List Bool) : (slice k i W).length=k := by
  simp [slice]

theorem slice_read (k i : Nat) (W : List Bool) (j : Nat) (hj:j<k) :
    (slice k i W).getD j false=W.getD (i*k+j) false := by
  simp [slice,List.getD,List.getElem?_eq_getElem,hj]

theorem slice_packing (k : Nat) (xs : List Nat) (i : Nat) (hi:i<xs.length) :
    slice k i (packing k xs)=word k (xs.getD i 0) := by
  apply List.ext_get
  · simp [slice_length,word_length]
  · intro j hj hj'
    have h : j<k := by simpa [slice_length] using hj
    have h' := slice_read k i (packing k xs) j h
    rw [packing_read _ _ _ _ hi h,←word_read _ _ _ h] at h'
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] at h'
    exact h'

theorem decode_packing (k : Nat) (xs : List Nat) (i : Nat) (hi:i<xs.length)
    (h : ∀ x∈xs,x<2^k) : decodeBits (slice k i (packing k xs))=xs.getD i 0 := by
  rw [slice_packing _ _ _ hi,decode_word_exact]
  apply h
  simpa [List.getD,List.getElem?_eq_getElem,hi] using List.getElem_mem hi

#print axioms word_length
#print axioms bool_mod_two
#print axioms decode_word
#print axioms decode_word_exact
#print axioms word_read
#print axioms word_bound
#print axioms repack_exact
#print axioms word_injective_on
#print axioms packing_length
#print axioms packing_marker
#print axioms packing_read
#print axioms packing_canon
#print axioms slice_length
#print axioms slice_read
#print axioms slice_packing
#print axioms decode_packing
end ATG.PaperIVSeries1082.Word
