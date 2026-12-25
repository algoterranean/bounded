import PaperIVSeries1082Word
namespace ATG.PaperIVSeries1082.Word
open ATG.BinaryPVCut

/-- Decode a finite slice of a bit function, in little-endian order. -/
def value : Nat → (Nat→Bool) → Nat
  | 0,_ => 0
  | k+1,f => value k f+2^k*(f k).toNat

theorem decode_append (x y : List Bool) :
    decodeBits (x++y)=decodeBits x+2^x.length*decodeBits y := by
  induction x with
  | nil => simp [decodeBits]
  | cons b x ih =>
    simp only [List.cons_append,decodeBits,ih,List.length_cons,pow_succ]
    ring

theorem value_decode (k : Nat) (f : Nat→Bool) :
    value k f = decodeBits (List.ofFn fun i : Fin k=> f i.val) := by
  induction k with
  | zero => simp [value,decodeBits]
  | succ k ih =>
    rw [value,ih,List.ofFn_succ_last,decode_append]
    simp [decodeBits]

theorem value_bound (k : Nat) (f : Nat→Bool) : value k f<2^k := by
  rw [value_decode]
  simpa using word_bound (List.ofFn fun i : Fin k=>f i.val)

theorem value_congr {k : Nat} {f g : Nat→Bool} (h : ∀ i<k,f i=g i) :
    value k f=value k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [value,value,ih (fun i hi=>h i (by omega)),h k (by omega)]

theorem value_word (k x : Nat) (h:x<2^k) : value k (fun i=>x.testBit i)=x := by
  rw [value_decode]
  have he : (List.ofFn fun i : Fin k=>x.testBit i.val)=word k x := by
    apply List.ext_get
    · simp [word_length]
    · intro j hj hj'
      have hc : j<k := by simpa using hj
      have hh := word_read k x j hc
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] at hh
      simp [hh]
  rw [he,decode_word_exact _ _ h]

theorem value_bits_injective (k : Nat) (f g : Nat→Bool) :
    value k f=value k g ↔ ∀ i<k,f i=g i := by
  constructor
  · intro h i hi
    let x := List.ofFn fun j : Fin k => f j.val
    let y := List.ofFn fun j : Fin k => g j.val
    have he : decodeBits x=decodeBits y := by simpa only [value_decode] using h
    have hlen : x.length=y.length := by simp [x,y]
    have heq : x=y := by
      rw [← repack_exact x,← repack_exact y,hlen,he]
    have hread := congrArg (fun w : List Bool=>w.getD i false) heq
    simpa [x,y,List.getD,hi] using hread
  · exact value_congr

def xor3 (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c
def maj (a b c : Bool) : Bool := (a&&b)||(a&&c)||(b&&c)
theorem fullAdder (a b c : Bool) :
    a.toNat+b.toNat+c.toNat=(xor3 a b c).toNat+2*(maj a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- The exact local ripple carry equations. They concern actual bits,
not opaque arithmetic evaluations on a supplied numeric value. -/
def AddLocal (k : Nat) (x y z c : Nat→Bool) : Prop :=
  ∀ i<k, z i=xor3 (x i) (y i) (c i) ∧ c (i+1)=maj (x i) (y i) (c i)

theorem addLocal_sound (k : Nat) (x y z c : Nat→Bool)
    (h : AddLocal k x y z c) :
    value k x+value k y+(c 0).toNat=value k z+2^k*(c k).toNat := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    have hprev := ih (fun i hi=>h i (by omega))
    have hrow := h k (by omega)
    have hf := fullAdder (x k) (y k) (c k)
    rw [← hrow.1,← hrow.2] at hf
    have hf' := congrArg (fun n : Nat=>2^k*n) hf
    simp only [Nat.mul_add,Nat.mul_assoc] at hf'
    simp only [value,pow_succ,Nat.mul_assoc]
    omega

/-- Actual carry chain, executable by bounded iteration on bit width. -/
def carry (x y : Nat→Bool) : Nat→Bool
  | 0 => false
  | i+1 => maj (x i) (y i) (carry x y i)
def sumBits (x y : Nat→Bool) (i : Nat) : Bool := xor3 (x i) (y i) (carry x y i)

theorem addLocal_complete (k : Nat) (x y : Nat→Bool) :
    AddLocal k x y (sumBits x y) (carry x y) := by
  intro i _
  exact ⟨rfl,rfl⟩

theorem add_noncoverflow (k : Nat) (x y : Nat→Bool)
    (h : value k x+value k y<2^k) :
    carry x y k=false ∧ value k (sumBits x y)=value k x+value k y := by
  have hs := addLocal_sound k x y _ _ (addLocal_complete k x y)
  simp only [carry,Bool.toNat_false,Nat.add_zero] at hs
  cases hc : carry x y k
  · simp [hc] at hs ⊢
    exact hs.symm
  · simp [hc] at hs
    omega

theorem add_local_exact (k : Nat) (x y z : Nat→Bool) :
    value k x+value k y=value k z ↔
      ∃ c : Nat→Bool, c 0=false ∧ c k=false ∧ AddLocal k x y z c := by
  constructor
  · intro h
    have ho : value k x+value k y<2^k := h ▸ value_bound k z
    obtain ⟨hc,hz⟩ := add_noncoverflow k x y ho
    have he := (value_bits_injective k _ _).mp (hz.trans h)
    refine ⟨carry x y,rfl,hc,?_⟩
    intro i hi
    have hm := addLocal_complete k x y i hi
    rw [he i hi] at hm
    exact hm
  · rintro ⟨c,h0,hk,h⟩
    simpa [h0,hk] using addLocal_sound k x y z c h

/-- A strict comparison is witnessed by the most significant different
bit; this uses only bounded bit positions. -/
def LessLocal (k : Nat) (x y : Nat→Bool) : Prop :=
  ∃ i<k,x i=false ∧ y i=true ∧ ∀ j<k,i<j→x j=y j

theorem less_local_exact (k : Nat) (x y : Nat→Bool) :
    LessLocal k x y ↔ value k x<value k y := by
  induction k with
  | zero => simp [LessLocal,value]
  | succ k ih =>
    have hx := value_bound k x
    have hy := value_bound k y
    constructor
    · rintro ⟨i,hi,hxi,hyi,higher⟩
      by_cases h : i=k
      · subst i
        simp [value,hxi,hyi]
        omega
      · have hlt : i<k := by omega
        have he := higher k (by omega) hlt
        have hsmall := ih.mp ⟨i,hlt,hxi,hyi,fun j hj hij=>higher j (by omega) hij⟩
        rw [value,value,he]
        omega
    · intro h
      rw [value,value] at h
      cases hX : x k <;> cases hY : y k
      · simp [hX,hY] at h
        obtain ⟨i,hi,hxi,hyi,hh⟩ := ih.mpr h
        refine ⟨i,by omega,hxi,hyi,?_⟩
        intro j hj hij
        by_cases hjk:j=k
        · simpa [hjk,hX,hY]
        · exact hh j (by omega) hij
      · exact ⟨k,by omega,hX,hY,by omega⟩
      · simp [hX,hY] at h
        omega
      · simp [hX,hY] at h
        obtain ⟨i,hi,hxi,hyi,hh⟩ := ih.mpr h
        refine ⟨i,by omega,hxi,hyi,?_⟩
        intro j hj hij
        by_cases hjk:j=k
        · simpa [hjk,hX,hY]
        · exact hh j (by omega) hij

#print axioms decode_append
#print axioms value_decode
#print axioms value_bound
#print axioms value_congr
#print axioms value_word
#print axioms value_bits_injective
#print axioms fullAdder
#print axioms addLocal_sound
#print axioms addLocal_complete
#print axioms add_noncoverflow
#print axioms add_local_exact
#print axioms less_local_exact
end ATG.PaperIVSeries1082.Word
