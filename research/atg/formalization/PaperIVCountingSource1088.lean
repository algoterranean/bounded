import PaperIVCountingInput1088
import PaperIVCoordinateOracle1087
namespace ATG.PaperIVCounting1088
open ATG.PaperIVBalanced1079 ATG.PaperIVCoordinate1087

theorem circuitInputDecode_size (xs : List Bool) (n k : Nat) (G : Program n k) (out : Wire n k)
    (h : circuitInputDecode xs=some ⟨n,k,G,out⟩) : n+k≤xs.length := by
  unfold circuitInputDecode at h
  cases hn : readUnary xs with
  | none => simp [hn] at h
  | some nr =>
    rcases nr with ⟨N,x⟩
    cases hk : readUnary x with
    | none => simp [hn,hk] at h
    | some kr =>
      rcases kr with ⟨K,y⟩
      cases hl : readWords (circuitWidth N K) (K*3+1) y with
      | none => simp [hn,hk,hl] at h
      | some l =>
        cases l with
        | nil => simp [hn,hk,hl] at h
        | cons o l =>
          by_cases ho:o<N+K+1
          · cases hG : parseProgram N K l with
            | none => simp [hn,hk,hl,ho,hG] at h
            | some H =>
              have hh : (some ⟨N,K,H,fromVar ⟨o,ho⟩⟩ : Option CircuitInstance)=
                some ⟨n,k,G,out⟩ := by simpa [hn,hk,hl,ho,hG] using h
              have he := Option.some.inj hh
              have hn' : N=n := congrArg Sigma.fst he
              have hk' : K=k := congrArg (fun v : CircuitInstance => v.2.1) he
              rw [readUnary_sound _ _ _ hn,readUnary_sound _ _ _ hk]
              simp only [List.length_append,unary_length]
              omega
          · simp [hn,hk,hl,ho] at h

/-- Total binary reduction, raw malformed circuit strings map to an empty
invalid coordinate query, and no branch enumeration is used. -/
def rawCircuitReduction (xs : List Bool) : List Bool :=
  match circuitInputDecode xs with
  | none => []
  | some ⟨_,_,G,out⟩ => circuitQueryBits G out

noncomputable def rawCircuitCount (xs : List Bool) : Nat :=
  match circuitInputDecode xs with
  | none => 0
  | some ⟨_,_,G,out⟩ => Nat.card (AcceptingInputs G out)

theorem rawCircuitReduction_roundtrip {n k : Nat} (G : Program n k) (out : Wire n k) :
    rawCircuitReduction (circuitInput G out)=circuitQueryBits G out := by
  simp [rawCircuitReduction,circuitInput_roundtrip]

theorem rawCircuitReduction_count (xs : List Bool) (d : Nat) (hd : 2≤d) :
    acceptedCount d (rawCircuitReduction xs)=rawCircuitCount xs := by
  cases h : circuitInputDecode xs with
  | none => simp [rawCircuitReduction,rawCircuitCount,h,acceptedCount,decode,readUnary]
  | some inst =>
    rcases inst with ⟨n,k,G,out⟩
    simp only [rawCircuitReduction,rawCircuitCount,h]
    exact circuitQueryBits_count G out d hd

theorem rawCircuitReduction_mod (xs : List Bool) (p d : Nat) (hd : 2≤d) :
    modAccept p d (rawCircuitReduction xs)=true ↔ rawCircuitCount xs%p≠0 := by
  simp [modAccept,rawCircuitReduction_count xs d hd]

theorem rawCircuitReduction_bound (xs : List Bool) :
    (rawCircuitReduction xs).length≤8*(9*xs.length+3)^2+16*(9*xs.length+3)+6 := by
  cases h : circuitInputDecode xs with
  | none => simp [rawCircuitReduction,h]
  | some inst =>
    rcases inst with ⟨n,k,G,out⟩
    simp only [rawCircuitReduction,h,circuitQueryBits_length]
    have hS := circuitInputDecode_size xs n k G out h
    have hP := Nat.pow_le_pow_left (show 9*(n+k)+3≤9*xs.length+3 by omega) 2
    omega

def satCircuitWitness {n k : Nat} (G : Program n k) (a : Fin n→Bool) : List Bool :=
  List.ofFn (extend G a)

theorem satCircuitWitness_length {n k : Nat} (G : Program n k) (a : Fin n→Bool) :
    (satCircuitWitness G a).length=n+k+1 := by simp [satCircuitWitness]

theorem satCircuitWitness_read {n k : Nat} (G : Program n k) (a : Fin n→Bool)
    (i : Fin (n+k+1)) : (satCircuitWitness G a).getD i.val false=extend G a i := by
  have hi : i.val<(satCircuitWitness G a).length := by simp [satCircuitWitness]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp only [Option.getD_some,satCircuitWitness,List.getElem_ofFn]

theorem circuitInput_witness_size {n k : Nat} (G : Program n k) (out : Wire n k) (a : Fin n→Bool) :
    (satCircuitWitness G a).length≤(circuitInput G out).length := by
  rw [satCircuitWitness_length,circuitInput_length]
  omega

def circuitOracleRecover (R : Nat→List Bool→Nat) (xs : List Bool) : Nat :=
  match circuitInputDecode xs with
  | none => 0
  | some ⟨_,_,G,out⟩ => oracleRecover R (circuitSourceBits G out)

theorem circuitOracleRecover_correct (R : Nat→List Bool→Nat) (xs : List Bool)
    (hR : ∀ n k (G : Program n k) out,
      circuitInputDecode xs=some ⟨n,k,G,out⟩ →
      ∀ p ys,(p,ys)∈requestList (circuitSourceBits G out) →
        R p ys=acceptedCount 2 ys%p) :
    circuitOracleRecover R xs=rawCircuitCount xs := by
  cases h : circuitInputDecode xs with
  | none => simp [circuitOracleRecover,rawCircuitCount,h]
  | some inst =>
    rcases inst with ⟨n,k,G,out⟩
    simp only [circuitOracleRecover,rawCircuitCount,h]
    rw [oracleRecover_correct _ _ (hR n k G out h), ← reduction_count_all _ 2 (by decide)]
    exact circuitQueryBits_count G out 2 (by decide)

#print axioms circuitInputDecode_size
#print axioms rawCircuitReduction_roundtrip
#print axioms rawCircuitReduction_count
#print axioms rawCircuitReduction_mod
#print axioms rawCircuitReduction_bound
#print axioms satCircuitWitness_length
#print axioms satCircuitWitness_read
#print axioms circuitInput_witness_size
#print axioms circuitOracleRecover_correct
end ATG.PaperIVCounting1088
