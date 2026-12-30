import GeoSISWord1095

/-! C1096: executable complete bounded verifier, on guarded, marked dense input
and on the exact fixed-width rank payload. This is an actual finite algorithm
with a checked characteristic predicate; representation in intrinsic PV
formed codes remains a separate obligation. -/
namespace ATG.GeoSISVerifier1096
open GeoSISPack1095 GeoSISLift1095 GeoSISBridge1095 GeoSISWord1095

def allN (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem allN_exact (n : Nat) (p : Nat → Bool) :
    allN n p = true ↔ ∀ i, i<n → p i=true := by
  simp [allN,List.all_eq_true,List.mem_range]

def checkCore (q n m : Nat) (A W : Nat→Nat→Nat) : Bool :=
  decide (W 0 0 = 1) &&
  allN (dim m) (fun i => allN (dim m) (fun j => decide (W i j < q))) &&
  allN (dim m) (fun i => allN (dim m) (fun j => decide (W i j = W j i))) &&
  allN (dim m) (fun i => allN (dim m) (fun j => decide (W i j = (W i 0 * W 0 j)%q))) &&
  allN m (fun i => decide (W 0 (ti m i)=W (zi i) (zi i))) &&
  allN m (fun i => decide (W (ti m i) (zi i)=W 0 (zi i))) &&
  allN n (fun r => decide (weighted m (A r) (fun i => W 0 (zi i))%q=0)) &&
  decide (sumN m (fun i=>W (zi i) (ui m i))%q=1)

def checkLit (q n m : Nat) (A W : Nat→Nat→Nat) : Bool :=
  checkCore q n m A W &&
  allN m (fun i => decide (W 0 (zi i)=0 ∨ W 0 (zi i)=1 ∨ W 0 (zi i)=q-1))

theorem checkLit_exact (q n m : Nat) (A W : Nat→Nat→Nat) :
    checkLit q n m A W = true ↔ LitPoint q n m A W := by
  simp only [checkLit,checkCore,Bool.and_eq_true_iff,allN_exact,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩
    exact ⟨a,(fun i j hi hj=>b i hi j hj),(fun i j hi hj=>c i hi j hj),(fun i j hi hj=>d i hi j hj),e,f,g,h,i⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.chart,(fun i hi j hj=>h.residue i j hi hj)⟩,(fun i hi j hj=>h.symm i j hi hj)⟩,(fun i hi j hj=>h.rank i j hi hj)⟩,h.square⟩,h.cube⟩,h.rows⟩,h.nonzero⟩,h.literal⟩

/-- Binary length with zero having length 0, as in the intrinsic binary PV
    presentation. For nonzero q it agrees with GeoSISPack.bitlen q. -/
def sizeNat (q : Nat) : Nat := if q=0 then 0 else bitlen q

theorem size_bound_exact (w b : Nat) : sizeNat w ≤ b ↔ w < 2^b := by
  by_cases hz : w=0
  · subst w; simp [sizeNat, Nat.two_pow_pos]
  · simp only [sizeNat, if_neg hz, bitlen]
    simpa only [Nat.succ_le_iff] using (Nat.log2_lt (n:=w) (k:=b) hz)

/-- Row-major field access from the low b-bit blocks. Direct division by
    the indexed binary shift, rather than enumerating all integers. -/
def readCell (q cols code r i : Nat) : Nat :=
  (code / 2^(bitlen q*(r*cols+i))) % 2^(bitlen q)

def inputPayloadLength (q n m : Nat) : Nat := n*m*bitlen q

def inputHeaderOK (q n m a : Nat) : Bool :=
  decide (3≤q ∧ 1≤n ∧ mapInputWidth q n ≤ m ∧ sizeNat a = inputPayloadLength q n m+1)

def markedInputOK (q n m a : Nat) : Bool :=
  if inputHeaderOK q n m a then
    allN n (fun r => allN m (fun i => decide (readCell q m a r i < q)))
  else false

def markedInputSem (q n m a : Nat) : Prop :=
  3≤q ∧ 1≤n ∧ mapInputWidth q n ≤ m ∧ sizeNat a = inputPayloadLength q n m+1 ∧
    ∀ r, r<n → ∀ i, i<m → readCell q m a r i < q

theorem markedInput_exact (q n m a : Nat) :
    markedInputOK q n m a = true ↔ markedInputSem q n m a := by
  unfold markedInputOK inputHeaderOK markedInputSem
  by_cases h : 3≤q ∧ 1≤n ∧ mapInputWidth q n ≤ m ∧ sizeNat a = inputPayloadLength q n m+1
  · simp [h,allN_exact]
  · simp only [h,decide_false,if_false,Bool.false_eq_true,false_iff]
    intro hs
    exact h ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩

/-- Malformed input has exactly the dummy witness zero. Valid input checks
    a length guard before any rank-vector loops or exponent extraction. -/
def verify (q n m a w : Nat) : Bool :=
  if markedInputOK q n m a then
    if sizeNat w ≤ dim m*dim m*bitlen q then
      checkLit q n m (readCell q m a) (readWord q m w)
    else false
  else decide (w=0)

def verifySem (q n m a w : Nat) : Prop :=
  if markedInputOK q n m a then
    w < 2^(dim m*dim m*bitlen q) ∧
      LitPoint q n m (readCell q m a) (readWord q m w)
  else w=0

theorem verify_exact (q n m a w : Nat) :
    verify q n m a w = true ↔ verifySem q n m a w := by
  unfold verify verifySem
  cases h : markedInputOK q n m a
  · simp
  · simp only [if_true]
    by_cases hb : sizeNat w ≤ dim m*dim m*bitlen q
    · simp [hb,checkLit_exact,(size_bound_exact _ _).1 hb]
    · have hn : ¬w < 2^(dim m*dim m*bitlen q) := fun hlt=>hb ((size_bound_exact _ _).2 hlt)
      simp [hb,hn]

/-- The marker guard establishes dense dimensions before all loops. -/
theorem legal_dimensions {q n m a : Nat} (h : markedInputSem q n m a) :
    n≤sizeNat a ∧ m≤sizeNat a ∧ bitlen q≤sizeNat a := by
  obtain ⟨hq,hn,hm,hl,_⟩:=h
  have he : 1≤bitlen q := by simp [bitlen]
  have hm' : 1≤m := by unfold mapInputWidth at hm; omega
  have hnm : n≤n*m := by simpa using Nat.mul_le_mul_left n hm'
  have hmn : m≤n*m := by simpa using Nat.mul_le_mul_right m hn
  have he' : bitlen q≤n*m*bitlen q := by
    have ht : 1≤n*m := Nat.mul_pos (by omega) (by omega)
    simpa using Nat.mul_le_mul_right (bitlen q) ht
  have hprod : n*m≤n*m*bitlen q := by
    simpa using Nat.mul_le_mul_left (n*m) he
  unfold inputPayloadLength at hl
  exact ⟨by omega,by omega,by omega⟩

#print axioms checkLit_exact
#print axioms markedInput_exact
#print axioms verify_exact
#print axioms legal_dimensions
end ATG.GeoSISVerifier1096
