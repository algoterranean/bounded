import PaperIVCountingGateCode1088
namespace ATG.PaperIVCounting1088
open ATG.PaperIVBalanced1079 ATG.PaperIVCoordinate1087 ATG.PaperIVSeries1082.Word

abbrev CircuitInstance := Σ n : Nat, Σ k : Nat, Program n k × Wire n k

def gateFieldAt {n k : Nat} (G : Program n k) (i : Fin (k*3)) : Nat :=
  codeField (encodeGate (G ⟨i.val/3,by omega⟩)) ⟨i.val%3,by omega⟩

def gateFields {n k : Nat} (G : Program n k) : List Nat := List.ofFn (gateFieldAt G)

def circuitWidth (n k : Nat) := n+k+6

def circuitInput {n k : Nat} (G : Program n k) (out : Wire n k) : List Bool :=
  unary n ++ unary k ++ word (circuitWidth n k) (toVar out).val ++
    (gateFields G).flatMap (word (circuitWidth n k))

def readGateCode (l : List Nat) (i : Nat) : GateCode :=
  ⟨l.getD (3*i) 0,l.getD (3*i+1) 0,l.getD (3*i+2) 0⟩

theorem gateField_read {n k : Nat} (G : Program n k) (i : Fin k) (j : Fin 3) :
    (gateFields G).getD (3*i.val+j.val) 0=codeField (encodeGate (G i)) j := by
  have hi : 3*i.val+j.val < (gateFields G).length := by simp [gateFields]; omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have hd : (3*i.val+j.val)/3=i.val := by omega
  have hm : (3*i.val+j.val)%3=j.val := by omega
  simp only [Option.getD_some,gateFields,List.getElem_ofFn,gateFieldAt]
  have hi' : (⟨(3*i.val+j.val)/3,by omega⟩ : Fin k)=i := Fin.ext hd
  have hj' : (⟨(3*i.val+j.val)%3,by omega⟩ : Fin 3)=j := Fin.ext hm
  rw [hj']
  exact congrArg (fun t : Fin k => codeField (encodeGate (G t)) j) hi'

theorem readGateCode_roundtrip {n k : Nat} (G : Program n k) (i : Fin k) :
    readGateCode (gateFields G) i.val=encodeGate (G i) := by
  unfold readGateCode
  have h0 := gateField_read G i (0:Fin 3)
  have h1 := gateField_read G i (1:Fin 3)
  have h2 := gateField_read G i (2:Fin 3)
  simp only [Fin.val_zero,Nat.add_zero] at h0
  simp only [Fin.val_one] at h1
  have ht : (2:Fin 3).val=2 := rfl
  rw [ht] at h2
  rw [h0,h1,h2,codeField_reconstruct]

def parseGate (n k : Nat) (l : List Nat) (i : Fin k) :
    Option (Op (Fin n⊕Fin i.val)) := decodeGate n i.val (readGateCode l i.val)

def parseProgram (n k : Nat) (l : List Nat) : Option (Program n k) :=
  if h : ∀ i : Fin k,(parseGate n k l i).isSome=true then
    some (fun i => (parseGate n k l i).get (h i))
  else none

theorem parseProgram_roundtrip {n k : Nat} (G : Program n k) :
    parseProgram n k (gateFields G)=some G := by
  have hr (i : Fin k) : parseGate n k (gateFields G) i=some (G i) := by
    rw [parseGate,readGateCode_roundtrip G i,decodeGate_roundtrip]
  have hh : ∀ i : Fin k,(parseGate n k (gateFields G) i).isSome=true := by
    intro i
    simp [hr i]
  unfold parseProgram
  rw [dif_pos hh]
  congr 1
  funext i
  exact Option.get_of_eq_some (hh i) (hr i)

def circuitInputDecode (xs : List Bool) : Option CircuitInstance := do
  let (n,xs) ← readUnary xs
  let (k,xs) ← readUnary xs
  let l ← readWords (circuitWidth n k) (k*3+1) xs
  match l with
  | [] => none
  | o::fields =>
    if ho:o<n+k+1 then do
      let G ← parseProgram n k fields
      pure ⟨n,k,G,fromVar ⟨o,ho⟩⟩
    else none

theorem gateFields_length {n k : Nat} (G : Program n k) :
    (gateFields G).length=k*3 := by simp [gateFields]

theorem gateFields_bit_bound {n k : Nat} (G : Program n k) (v : Nat) (hv : v∈gateFields G) :
    v<2^(circuitWidth n k) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  have h := gateFields_bound (G ⟨i.val/3,by omega⟩) ⟨i.val%3,by omega⟩
  have hi : i.val/3<k := by omega
  have hs : n+i.val/3+6≤circuitWidth n k := by unfold circuitWidth; omega
  exact h.trans (hs.trans_lt Nat.lt_two_pow_self)

theorem circuitInput_roundtrip {n k : Nat} (G : Program n k) (out : Wire n k) :
    circuitInputDecode (circuitInput G out)=some ⟨n,k,G,out⟩ := by
  have ho : (toVar out).val<2^(circuitWidth n k) := by
    have hb := (toVar out).isLt
    have hc : circuitWidth n k<2^(circuitWidth n k) := Nat.lt_two_pow_self
    unfold circuitWidth at *
    omega
  have hr := readWords_encode (circuitWidth n k) ((toVar out).val :: gateFields G) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ho
    · exact gateFields_bit_bound G v hv)
  simp only [List.length_cons,gateFields_length,List.flatMap_cons] at hr
  simp [circuitInputDecode,circuitInput,List.append_assoc,readUnary_encode,hr,
    (toVar out).isLt,parseProgram_roundtrip,fromVar_toVar]
 
theorem circuitInput_length {n k : Nat} (G : Program n k) (out : Wire n k) :
    (circuitInput G out).length = n+k+2+(k*3+1)*circuitWidth n k := by
  simp only [circuitInput,List.length_append,unary_length,word_length,flat_length,gateFields_length,
    Nat.add_mul,Nat.one_mul]
  omega

#print axioms gateField_read
#print axioms readGateCode_roundtrip
#print axioms parseProgram_roundtrip
#print axioms gateFields_length
#print axioms gateFields_bit_bound
#print axioms circuitInput_roundtrip
#print axioms circuitInput_length
end ATG.PaperIVCounting1088
