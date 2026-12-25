import PaperIVCoordinateDecode1087
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

abbrev CNFInstance := Σ n : Nat, Σ m : Nat, CNF3 n m

def literalCode {n : Nat} (l : Fin n × Bool) : Nat :=
  2*l.1.val + l.2.toNat

theorem literalCode_lt {n : Nat} (l : Fin n × Bool) : literalCode l<2*n := by
  have hv := l.1.isLt
  cases hb : l.2 <;> simp [literalCode,hb] <;> omega

def codeAt {n m : Nat} (F : CNF3 n m) (i : Fin (m*3)) : Nat :=
  literalCode (F ⟨i.val/3,by omega⟩ ⟨i.val%3,by omega⟩)

def rawCNF {n m : Nat} (F : CNF3 n m) : List Nat := List.ofFn (codeAt F)

def sourceBits {n m : Nat} (F : CNF3 n m) : List Bool :=
  unary n++unary m++(rawCNF F).flatMap (word (2*n+1))

def fromCodes (n m : Nat) (l : List Nat) (hlen : l.length=m*3)
    (hb : ∀ x∈l,x<2*n) : CNF3 n m :=
  fun j k =>
    let i := 3*j.val+k.val
    let h : i<l.length := by omega
    let x := l[i]
    (⟨x/2,by
        have hh := hb x (List.getElem_mem h)
        omega⟩,decide (x%2=1))

theorem fromCodes_raw {n m : Nat} (F : CNF3 n m)
    (hlen : (rawCNF F).length=m*3) (hb : ∀ x∈rawCNF F,x<2*n) :
    fromCodes n m (rawCNF F) hlen hb=F := by
  funext j k
  have hi : 3*j.val+k.val<m*3 := by omega
  have hd : (3*j.val+k.val)/3=j.val := by omega
  have hm : (3*j.val+k.val)%3=k.val := by omega
  simp only [fromCodes,rawCNF,List.getElem_ofFn,codeAt,hd,hm,literalCode]
  apply Prod.ext
  · apply Fin.ext
    have h : (F j k).2.toNat ≤ 1 := by cases (F j k).2 <;> decide
    change (2*(F j k).1.val+(F j k).2.toNat)/2=(F j k).1.val
    omega
  · change decide ((2*(F j k).1.val+(F j k).2.toNat)%2=1)=(F j k).2
    cases h : (F j k).2 <;> simp [h] <;> omega

def sourceDecode (xs : List Bool) : Option CNFInstance := do
  let (n,xs) ← readUnary xs
  let (m,xs) ← readUnary xs
  let l ← readWords (2*n+1) (m*3) xs
  if h : l.length=m*3 ∧ ∀ x∈l,x<2*n then
    some ⟨n,m,fromCodes n m l h.1 h.2⟩
  else none

theorem rawCNF_length {n m : Nat} (F : CNF3 n m) :
    (rawCNF F).length=m*3 := by simp [rawCNF]

theorem rawCNF_bound {n m : Nat} (F : CNF3 n m) :
    ∀ x∈rawCNF F,x<2*n := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact literalCode_lt _

theorem sourceDecode_roundtrip {n m : Nat} (F : CNF3 n m) :
    sourceDecode (sourceBits F)=some ⟨n,m,F⟩ := by
  have hw : ∀ x∈rawCNF F,x<2^(2*n+1) :=
    fun x hx => (rawCNF_bound F x hx).trans (by
      have ht := (Nat.lt_two_pow_self : 2*n+1 < 2^(2*n+1))
      omega)
  have hr := readWords_encode (2*n+1) (rawCNF F) hw
  rw [rawCNF_length F] at hr
  have hh : (rawCNF F).length=m*3 ∧ ∀ x∈rawCNF F,x<2*n :=
    ⟨rawCNF_length F,rawCNF_bound F⟩
  simp [sourceDecode,sourceBits,List.append_assoc,readUnary_encode,hr,hh,rawCNF_bound,fromCodes_raw]
  exact rawCNF_bound F

theorem sourceBits_length {n m : Nat} (F : CNF3 n m) :
    (sourceBits F).length=n+m+2+(m*3)*(2*n+1) := by
  simp only [sourceBits,List.length_append,unary_length,flat_length,rawCNF_length]
  omega

-- Raw-input reduction is total. Malformed source inputs map to the
-- empty string, which is not a valid target query.
def reduction (xs : List Bool) : List Bool :=
  match sourceDecode xs with
  | none => []
  | some ⟨_,_,F⟩ => cnfBits F

theorem reduction_roundtrip {n m : Nat} (F : CNF3 n m) :
    reduction (sourceBits F)=cnfBits F := by
  simp [reduction,sourceDecode_roundtrip]

theorem reduction_bad_source (xs : List Bool) (h : sourceDecode xs=none)
    (p d : Nat) :
    modAccept p d (reduction xs)=false := by
  simp [reduction,h,modAccept,acceptedCount,decode,readUnary]

theorem reduction_generated_bound {n m : Nat} (F : CNF3 n m) :
    (reduction (sourceBits F)).length ≤ 8*((sourceBits F).length+1)^2+16*((sourceBits F).length+1)+6 := by
  rw [reduction_roundtrip,cnfBits_length,sourceBits_length]
  have h : n+m ≤ n+m+2+m*3*(2*n+1)+1 := by omega
  have hh := Nat.pow_le_pow_left h 2
  omega

#print axioms literalCode_lt
#print axioms fromCodes_raw
#print axioms rawCNF_length
#print axioms rawCNF_bound
#print axioms sourceDecode_roundtrip
#print axioms sourceBits_length
#print axioms reduction_roundtrip
#print axioms reduction_bad_source
#print axioms reduction_generated_bound
end ATG.PaperIVCoordinate1087
