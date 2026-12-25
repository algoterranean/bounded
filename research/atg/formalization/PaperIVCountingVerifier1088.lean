import PaperIVCountingEval1088
namespace ATG.PaperIVCounting1088
open ATG.PaperIVBalanced1079 ATG.PaperIVCoordinate1087

def inputBits (n : Nat) (a : List Bool) : Fin n→Bool :=
  fun i => a.getD i.val false

theorem inputBits_ofFn {n : Nat} (a : Fin n→Bool) :
    inputBits n (List.ofFn a)=a := by
  funext i
  have hi : i.val<(List.ofFn a).length := by simp
  unfold inputBits
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp only [Option.getD_some,List.getElem_ofFn]

theorem ofFn_inputBits (n : Nat) (a : List Bool) (ha : a.length=n) :
    List.ofFn (inputBits n a)=a := by
  apply List.ext_get
  · simp [ha]
  · intro i hi h
    simp only [List.getElem_ofFn,inputBits,List.get_eq_getElem]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    rfl

/-- Executable verifier for one proposed n-bit source branch. It performs
an actual forward scan, not a recursive unfolded Boolean expression. -/
def typedCircuitVerify {n k : Nat} (G : Program n k) (out : Wire n k)
    (mask : List Bool) : Bool :=
  decide (mask.length=n) && scanOutput G (inputBits n mask) out

def rawCircuitVerify (xs mask : List Bool) : Bool :=
  match circuitInputDecode xs with
  | none => false
  | some ⟨_,_,G,out⟩ => typedCircuitVerify G out mask

theorem typedCircuitVerify_exact {n k : Nat} (G : Program n k) (out : Wire n k) (mask : List Bool) :
    typedCircuitVerify G out mask=true ↔
      mask.length=n ∧ valuation G true (inputBits n mask) out=true := by
  simp [typedCircuitVerify,scanOutput_exact]

def circuitVerifierEquiv {n k : Nat} (G : Program n k) (out : Wire n k) :
    AcceptingInputs G out ≃ {mask : List Bool // typedCircuitVerify G out mask=true} where
  toFun a := ⟨List.ofFn a.val,(typedCircuitVerify_exact G out _).mpr
    ⟨by simp,by rw [inputBits_ofFn]; exact a.property⟩⟩
  invFun mask := ⟨inputBits n mask.val,((typedCircuitVerify_exact G out _).mp mask.property).2⟩
  left_inv a := Subtype.ext (inputBits_ofFn a.val)
  right_inv mask := Subtype.ext (ofFn_inputBits n mask.val
    ((typedCircuitVerify_exact G out _).mp mask.property).1)

theorem rawCircuitVerify_bound (xs mask : List Bool) (h : rawCircuitVerify xs mask=true) :
    mask.length≤xs.length := by
  cases hd : circuitInputDecode xs with
  | none => simp [rawCircuitVerify,hd] at h
  | some inst =>
    rcases inst with ⟨n,k,G,out⟩
    simp only [rawCircuitVerify,hd] at h
    have hh := (typedCircuitVerify_exact G out mask).mp h
    have hs := circuitInputDecode_size xs n k G out hd
    omega

theorem rawCircuitVerify_count (xs : List Bool) :
    Nat.card {mask : List Bool // rawCircuitVerify xs mask=true}=rawCircuitCount xs := by
  cases hd : circuitInputDecode xs with
  | none =>
    simp only [rawCircuitCount,hd]
    have hEmpty : IsEmpty {mask : List Bool // rawCircuitVerify xs mask=true} := ⟨fun x => by
      have hh := x.property
      simp [rawCircuitVerify,hd] at hh⟩
    exact Nat.card_of_isEmpty
  | some inst =>
    rcases inst with ⟨n,k,G,out⟩
    simp only [rawCircuitCount,hd]
    have e : {mask : List Bool // rawCircuitVerify xs mask=true} ≃
        {mask : List Bool // typedCircuitVerify G out mask=true} :=
      { toFun := fun x => ⟨x.val,by simpa [rawCircuitVerify,hd] using x.property⟩
        invFun := fun x => ⟨x.val,by simpa [rawCircuitVerify,hd] using x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr (e.trans (circuitVerifierEquiv G out).symm)

theorem binaryReduction_branch_count (xs : List Bool) (d : Nat) (hd : 2≤d) :
    acceptedCount d (rawCircuitReduction xs)=Nat.card {mask : List Bool // rawCircuitVerify xs mask=true} := by
  rw [rawCircuitReduction_count xs d hd,rawCircuitVerify_count]

#print axioms inputBits_ofFn
#print axioms ofFn_inputBits
#print axioms typedCircuitVerify_exact
#print axioms circuitVerifierEquiv
#print axioms rawCircuitVerify_bound
#print axioms rawCircuitVerify_count
#print axioms binaryReduction_branch_count
end ATG.PaperIVCounting1088
