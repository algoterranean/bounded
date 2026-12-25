import PaperIVCoordinateAccum1088

/-! Full arithmetic/mask-checking portion of the coordinate verifier on
actual parsed and padded register tapes. Each primitive is a forward
finite-control tape transducer with checked transition recurrence.
No decoded natural is used during verification. The decoder and
physical multi-pass orchestration are separate from this layer. -/
namespace ATG.PaperIVCoordinate1088
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1077
open ATG.PaperIVCoordinate1087
set_option linter.unusedSectionVars false

def lengthPass : List (List Bool) → List Bool → Bool × Nat
  | [],[] => (true,1)
  | _::ws,_::bs => let z:=lengthPass ws bs; (z.1,z.2+1)
  | _,_ => (false,1)

theorem lengthPass_exact (ws : List (List Bool)) (bs : List Bool) :
    (lengthPass ws bs).2≤ws.length+1 ∧
    ((lengthPass ws bs).1=true ↔ bs.length=ws.length) := by
  induction ws generalizing bs with
  | nil => cases bs <;> simp [lengthPass]
  | cons w ws ih =>
    cases bs with
    | nil => simp [lengthPass]
    | cons b bs =>
      obtain ⟨ht,he⟩ := ih bs
      exact ⟨by simp [lengthPass]; omega,by simpa [lengthPass] using he⟩

theorem weightedSum_true (ws : List Nat) :
    weightedSum ws (List.replicate ws.length true)=ws.sum := by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>simp [List.replicate_succ,weightedSum,ih]

/-- The bit verifier performs arithmetic even for a wrong-size proposed
mask, then rejects by lengthPass. Thus no unchecked malformed shortcut. -/
def verifyParsed (triple : Bool) (k depth : Nat)
    (target : List Bool) (weights : List (List Bool)) (mask : List Bool) : Bool × Nat :=
  let all := sumPass weights (List.replicate weights.length true) (zeroReg k)
  let chosen := sumPass weights mask (zeroReg k)
  let deg := powPass triple depth (oneReg k)
  let c₁ := comparePass target deg.bits false
  let c₂ := comparePass all.bits deg.bits false
  let ce := equalPass chosen.bits target
  let cl := lengthPass weights mask
  (c₁.less && c₂.less && ce.1 && cl.1,
    all.ticks+chosen.ticks+deg.ticks+2*(c₁.ticks+c₂.ticks+ce.2)+cl.2+
      4*k+2*weights.length+10)

/-- Exact decomposed operation count, including zero/one buffer
initialization, all-true mask emission, and return scans. -/
def parsedBudget (k depth s : Nat) : Nat :=
    2*((2*(k+1)+1)*s+1) + ((4*(k+1)+2)*depth+1) +
      2*(4*(k+1))+(s+1)+4*k+2*s+10

theorem verifyParsed_exact (triple : Bool) (k depth : Nat)
    (target : List Bool) (ws : List (List Bool)) (mask : List Bool)
    (hk : 0<k) (ht : target.length=k)
    (hw : ∀ w∈ws,w.length=k)
    (hs : (ws.map decodeBits).sum < 2^k)
    (hd : (radix triple)^depth<2^k) :
    (verifyParsed triple k depth target ws mask).2≤parsedBudget k depth ws.length ∧
    ((verifyParsed triple k depth target ws mask).1=true ↔
      decodeBits target<(radix triple)^depth ∧
      (ws.map decodeBits).sum<(radix triple)^depth ∧
      weightedSum (ws.map decodeBits) mask=decodeBits target ∧ mask.length=ws.length) := by
  obtain ⟨haL,haT,haE⟩ := sumPass_exact ws (List.replicate ws.length true) (zeroReg k)
    (by simpa [zeroReg_length] using hw) (by simpa [zeroReg_decode,zeroReg_length] using hs)
  obtain ⟨hcL,hcT,hcE⟩ := sumPass_exact ws mask (zeroReg k)
    (by simpa [zeroReg_length] using hw) (by simpa [zeroReg_decode,zeroReg_length] using hs)
  obtain ⟨hpL,hpT,hpE⟩ := powPass_exact triple depth (oneReg k)
    (by simpa [oneReg_decode k hk,oneReg_length] using hd)
  simp only [zeroReg_length] at haL haT hcL hcT
  simp only [oneReg_length] at hpL hpT
  simp only [oneReg_decode k hk,Nat.one_mul] at hpE
  simp only [zeroReg_decode,Nat.zero_add] at haE hcE
  have he : List.replicate ws.length true=List.replicate (ws.map decodeBits).length true := by simp
  rw [he,weightedSum_true] at haE
  simp only [List.length_map] at haE
  obtain ⟨h₁T,h₁E⟩ := comparePass_exact target (powPass triple depth (oneReg k)).bits false (ht.trans hpL.symm)
  obtain ⟨h₂T,h₂E⟩ := comparePass_exact
    (sumPass ws (List.replicate ws.length true) (zeroReg k)).bits
    (powPass triple depth (oneReg k)).bits false (haL.trans hpL.symm)
  obtain ⟨heT,heE⟩ := equalPass_exact (sumPass ws mask (zeroReg k)).bits target (hcL.trans ht.symm)
  obtain ⟨hlT,hlE⟩ := lengthPass_exact ws mask
  constructor
  · unfold verifyParsed parsedBudget
    simp only
    rw [ht] at h₁T
    rw [haL] at h₂T
    rw [hcL] at heT
    omega
  · unfold verifyParsed
    simp only [Bool.and_eq_true]
    rw [h₁E,h₂E,heE,hlE,hpE,haE,hcE]
    simp
    tauto

theorem parsedBudget_polynomial (L k depth s : Nat)
    (hk : k≤2*L+1) (hd : depth≤L) (hs : s≤L) :
    parsedBudget k depth s≤100*(L+1)^2 := by
  unfold parsedBudget
  have ha : (2*(k+1)+1)*s ≤ (4*L+5)*L := Nat.mul_le_mul (by omega) hs
  have hb : (4*(k+1)+2)*depth≤(8*L+10)*L := Nat.mul_le_mul (by omega) hd
  have hpos : 0≤L^2 := Nat.zero_le _
  nlinarith

/-- If a decoded query is padded to fixed width 2|input|+1, its
arithmetic and mask verifier is the actual C1087 branch predicate. The
word serialization in this theorem describes the bit tape contents,
not a numeric arithmetic shortcut used by verifyParsed. -/
theorem verifyParsed_matches_decode (triple : Bool) (input mask : List Bool) (q : Query)
    (h : decode input=some q) :
    let k:=2*input.length+1
    let target:=word k q.target
    let ws:=q.weights.map (word k)
    (verifyParsed triple k q.depth target ws mask).1=
      verify (radix triple) input mask ∧
      (verifyParsed triple k q.depth target ws mask).2≤100*(input.length+1)^2 := by
  dsimp only
  let k:=2*input.length+1
  have hd3 : radix triple≤3 := by cases triple <;> decide
  obtain ⟨hs,hn,hSum,hTarget,hDegree,_⟩ := decoded_register_bounds input q (radix triple) hd3 h
  obtain ⟨_,_,_,hw⟩ := decode_polynomial_bounds input q h
  have hwSmall (w : Nat) (hm : w∈q.weights) : w<2^k := by
    apply (hw w hm).trans_le
    exact Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have hmap : (q.weights.map (word k)).map decodeBits=q.weights := by
    simp only [List.map_map]
    calc
      List.map (decodeBits ∘ word k) q.weights = List.map id q.weights :=
        List.map_congr_left (fun w hm=>decode_word_exact k w (hwSmall w hm))
      _ = q.weights := List.map_id _
  have hwL : ∀ w∈q.weights.map (word k),w.length=k := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact word_length k v
  have hT : decodeBits (word k q.target)=q.target := decode_word_exact k _ hTarget
  obtain ⟨htick,hex⟩ := verifyParsed_exact triple k q.depth (word k q.target)
    (q.weights.map (word k)) mask (by dsimp [k]; omega) (word_length _ _) hwL
    (by rwa [hmap]) hDegree
  rw [hmap,hT,List.length_map] at hex
  refine ⟨?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [hex]
    simp [verify,h,valid]
    tauto
  · apply htick.trans
    rw [List.length_map]
    exact parsedBudget_polynomial input.length k q.depth q.weights.length (by omega) hn hs

#print axioms lengthPass_exact
#print axioms weightedSum_true
#print axioms verifyParsed_exact
#print axioms parsedBudget_polynomial
#print axioms verifyParsed_matches_decode
end ATG.PaperIVCoordinate1088
