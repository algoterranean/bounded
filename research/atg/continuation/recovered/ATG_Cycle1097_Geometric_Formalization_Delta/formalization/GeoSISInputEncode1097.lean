import GeoSISPVSentence1097

/-! Exact dense-input encoding and reverse SIS extraction on original input.
The high marker ensures the input bit length, even if all residues vanish. -/
namespace ATG.GeoSISInputEncode1097
open ATG.GeoSISPack1095 ATG.GeoSISLift1095 ATG.GeoSISBridge1095 ATG.GeoSISWord1095
open ATG.GeoSISVerifier1096 ATG.GeoSISMarkedTotal1096 ATG.GeoSISSigned1097
open ATG.GeoSISPVSentence1097 ATG.GeoSISPVVerify1097 ATG.BinaryPVFormation

def flatInput (n m:Nat)(A:List (List Nat)):List Nat:=
  List.ofFn (fun k:Fin (n*m)=>denseA A (k.val/m) (k.val%m))

theorem flatInput_length (n m:Nat)(A:List (List Nat)):(flatInput n m A).length=n*m :=by
  simp [flatInput]

theorem input_entry_bounded {q n m:Nat}{A:List (List Nat)}(h:DenseLegal q n m A)
    {r i:Nat}(hr:r<n)(hi:i<m):denseA A r i<q :=by
  have hrA:r<A.length:=by rwa [h.2.2.2.1]
  have hrow: A[r].length=m :=(h.2.2.2.2 A[r] (List.getElem_mem hrA)).1
  have hiA:i<A[r].length:=by rwa [hrow]
  unfold denseA
  rw [getD_in_range _ _ [] hrA,getD_in_range _ _ 0 hiA]
  exact (h.2.2.2.2 A[r] (List.getElem_mem hrA)).2 _ (List.getElem_mem hiA)

theorem flatInput_bounded {q n m:Nat}{A:List (List Nat)}(h:DenseLegal q n m A):
    ∀ v∈flatInput n m A,v<q :=by
  intro v hv
  obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hv
  have hk':k<n*m:=by rwa [flatInput_length] at hk
  have hm:0<m:=by have hh:=h.2.2.1;unfold mapInputWidth at hh;omega
  unfold flatInput
  rw [List.getElem_ofFn]
  exact input_entry_bounded h ((Nat.div_lt_iff_lt_mul hm).2 hk') (Nat.mod_lt _ hm)

theorem flatInput_read (n m:Nat)(A:List (List Nat))(r i:Nat)(hr:r<n)(hi:i<m):
    (flatInput n m A).getD (r*m+i) 0=denseA A r i :=by
  have hm:0<m:=by omega
  have hx:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt hr)
  change (r+1)*m≤n*m at hx
  rw [Nat.add_mul,Nat.one_mul] at hx
  have hk:r*m+i<(flatInput n m A).length:=by rw [flatInput_length];omega
  rw [getD_in_range _ _ _ hk]
  unfold flatInput
  rw [List.getElem_ofFn]
  have hd:(r*m+i)/m=r:=by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hi,Nat.zero_add]
  have hmod:(r*m+i)%m=i:=by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  simp [hd,hmod]

def encodeInput (q n m:Nat)(A:List (List Nat)):Nat:=
  2^(inputPayloadLength q n m)+pack (2^bitlen q) (flatInput n m A)

theorem input_body_bound {q n m:Nat}{A:List (List Nat)}(h:DenseLegal q n m A):
    pack (2^bitlen q) (flatInput n m A) < 2^(inputPayloadLength q n m) :=by
  have hh:=pack_lt (2^bitlen q) (flatInput n m A)
    (fun v hv=>Nat.lt_trans (flatInput_bounded h v hv) (q_lt_base q (by have hq:=h.1;omega)))
  rw [flatInput_length,←Nat.pow_mul,Nat.mul_comm (bitlen q)] at hh
  exact hh

theorem encodeInput_size {q n m:Nat}{A:List (List Nat)}(h:DenseLegal q n m A):
    sizeNat (encodeInput q n m A)=inputPayloadLength q n m+1 :=by
  have hcore:=input_body_bound h
  have hlow:2^(inputPayloadLength q n m)≤encodeInput q n m A:=by unfold encodeInput;omega
  have hhigh:encodeInput q n m A<2^(inputPayloadLength q n m+1):=by
    unfold encodeInput
    rw [Nat.pow_succ]
    omega
  have h1: sizeNat (encodeInput q n m A)≤ inputPayloadLength q n m+1:=
    (size_bound_exact _ _).2 hhigh
  have h2:¬sizeNat (encodeInput q n m A)≤ inputPayloadLength q n m:=fun hle=>
    (Nat.not_lt_of_ge hlow) ((size_bound_exact _ _).1 hle)
  omega

theorem digits_high_marker (B k s:Nat)(hB:0<B):
    digits B (k+B^s) s=digits B k s :=by
  induction s generalizing k with
  | zero=>rfl
  | succ s ih=>
    rw [digits,digits,Nat.pow_succ,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ hB,ih]

theorem encodeInput_read {q n m:Nat}{A:List (List Nat)}(h:DenseLegal q n m A)
    (r i:Nat)(hr:r<n)(hi:i<m):
    readCell q m (encodeInput q n m A) r i=denseA A r i :=by
  let B:=2^bitlen q
  let xs:=flatInput n m A
  have hB:0<B:=Nat.two_pow_pos _
  have hbound:∀ v∈xs,v<B:=fun v hv=>Nat.lt_trans (flatInput_bounded h v hv)
    (q_lt_base q (by have hq:=h.1;omega))
  have hmarker:2^(inputPayloadLength q n m)=B^(n*m):=by
    unfold B inputPayloadLength
    rw [←Nat.pow_mul,Nat.mul_comm (bitlen q)]
  have hm:0<m:=by omega
  have hx:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt hr)
  change (r+1)*m≤n*m at hx
  rw [Nat.add_mul,Nat.one_mul] at hx
  have hk:r*m+i<n*m:=by omega
  have hd:digits B (encodeInput q n m A) (n*m)=xs:=by
    rw [encodeInput,hmarker,Nat.add_comm]
    change digits B (pack B xs+B^(n*m)) (n*m)=xs
    rw [digits_high_marker _ _ _ hB,←flatInput_length n m A]
    exact unpack_pack B hB xs hbound
  unfold readCell
  change (encodeInput q n m A / 2^(bitlen q*(r*m+i)))%B=denseA A r i
  rw [Nat.pow_mul,←digits_getD B (encodeInput q n m A) (n*m) (r*m+i) hk,hd]
  exact flatInput_read n m A r i hr hi

theorem encodeInput_legal {q n m:Nat}{A:List (List Nat)}(h:DenseLegal q n m A):
    markedInputSem q n m (encodeInput q n m A) :=by
  refine ⟨h.1,h.2.1,h.2.2.1,encodeInput_size h,?_⟩
  intro r hr i hi
  rw [encodeInput_read h r i hr hi]
  exact input_entry_bounded h hr hi

/-- The signed small-kernel output is relative to the original matrix,
    not merely to a separate abstract geometric input. -/
theorem accepted_original_sis_kernel {q n m w:Nat}{A:List (List Nat)}
    (h:DenseLegal q n m A)(hp:Nat.Prime q)
    (hw:evalCode pureVerifierCode ![q,n,m,encodeInput q n m A,w]=1):
    (∀ i,i<m→signedVector q (readWord q m w) i=-1 ∨
      signedVector q (readWord q m w) i=0 ∨ signedVector q (readWord q m w) i=1) ∧
    (∃ i,i<m∧signedVector q (readWord q m w) i≠0) ∧
    (∀ r,r<n→sumI m (fun i=>(denseA A r i:Int)*signedVector q (readWord q m w) i)%(q:Int)=0) ∧
    sumN m (fun i=>(signedVector q (readWord q m w) i).natAbs^2)≤m :=by
  obtain ⟨hter,hne,hrows,hnorm⟩:=accepted_prime_signed_kernel q n m (encodeInput q n m A) w hp (encodeInput_legal h) hw
  refine ⟨hter,hne,?_,hnorm⟩
  intro r hr
  have he:sumI m (fun i=>(denseA A r i:Int)*signedVector q (readWord q m w) i)=
      sumI m (fun i=>(readCell q m (encodeInput q n m A) r i:Int)*signedVector q (readWord q m w) i):=by
    have hh:∀ k,k≤m→sumI k (fun i=>(denseA A r i:Int)*signedVector q (readWord q m w) i)=
      sumI k (fun i=>(readCell q m (encodeInput q n m A) r i:Int)*signedVector q (readWord q m w) i):=by
      intro k hk
      induction k with
      | zero=>rfl
      | succ k ih=>
        rw [sumI,sumI,ih (by omega),encodeInput_read h r k hr (by omega)]
    exact hh m (by omega)
  rw [he]
  exact hrows r hr

#print axioms encodeInput_legal
#print axioms accepted_original_sis_kernel
end ATG.GeoSISInputEncode1097
