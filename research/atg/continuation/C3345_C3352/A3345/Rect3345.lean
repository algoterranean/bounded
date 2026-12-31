import Std
namespace Rect3345

def count (W C : Nat) := W + 3 * C
def coreId (W C side k : Nat) := W + side * C + k

theorem core_bounded (W C side k : Nat) (hs : side < 3) (hk : k < C) :
    W ≤ coreId W C side k ∧ coreId W C side k < count W C := by
  unfold coreId count
  have h0 := Nat.mul_le_mul_right C (show side + 1 ≤ 3 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h0
  omega

theorem core_decode (W C side k : Nat) (hC : 0 < C) (hk : k < C) :
    (coreId W C side k - W) / C = side ∧
    (coreId W C side k - W) % C = k := by
  have he : coreId W C side k - W = k + side * C := by unfold coreId; omega
  rw [he, Nat.add_mul_div_right _ _ hC, Nat.add_mul_mod_self_right]
  simp [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]

def rowIndex (s a w v : Nat) := 36 * s + 9 * a + 3 * w + v

theorem row_bounded (q s a w v : Nat) (hs : s < q) (ha : a < 4)
    (hw : w < 3) (hv : v < 3) : rowIndex s a w v < 36*q := by
  unfold rowIndex
  omega

theorem row_decode (s a w v : Nat) (ha : a < 4) (hw : w < 3) (hv : v < 3) :
    rowIndex s a w v / 36 = s ∧
    rowIndex s a w v % 36 / 9 = a ∧
    rowIndex s a w v % 9 / 3 = w ∧ rowIndex s a w v % 3 = v := by
  unfold rowIndex
  omega

def codeLen (q b : Nat) := q + 1 + 36*q*(b+12) + 1
def rowStart (q b idx : Nat) := q+1+idx*(b+12)

theorem row_bit_bounded (q b idx k : Nat) (hi : idx < 36*q) (hk : k < b+12) :
    rowStart q b idx + k + 1 < codeLen q b := by
  have h := Nat.mul_le_mul_right (b+12) (show idx+1≤36*q by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold rowStart codeLen
  omega

theorem row_disjoint (q b i j k l : Nat) (hi : i < j) (hk : k < b+12) :
    rowStart q b i+k < rowStart q b j+l := by
  have h := Nat.mul_le_mul_right (b+12) (show i+1≤j by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold rowStart
  omega

theorem length_bound (q b : Nat) (hb : b ≤ q+2) :
    codeLen q b ≤ 40*(q+14)*(q+14) := by
  have h := Nat.mul_le_mul_left (36*q) (show b+12≤q+14 by omega)
  have h' := Nat.mul_le_mul_right (q+14) (show 36*q ≤ 36*(q+14) by omega)
  have h'' : q+2 ≤ 4*(q+14)*(q+14) := by
    have hh := Nat.le_mul_of_pos_right (4*(q+14)) (show 0<q+14 by omega)
    omega
  have hm : 36*(q+14)*(q+14)+4*(q+14)*(q+14)=40*(q+14)*(q+14) := by
    rw [←Nat.add_mul,←Nat.add_mul]
  unfold codeLen
  omega

-- The exact fixed wrapper offset and canonical dest width.
def wrapperCount (C : Nat) := 67 + C
def wrapperCoreId (i : Nat) := 67 + i

theorem wrapper_offset (C i : Nat) (hi : i<C) :
    wrapperCoreId i < wrapperCount C ∧
    wrapperCoreId i - 67 = i := by
  unfold wrapperCoreId wrapperCount
  omega

def wireWidth (q : Nat) := (q+1).log2+1

theorem wire_width (q d : Nat) (hd : d≤q+1) :
    d < 2^(wireWidth q) ∧ wireWidth q≤q+2 := by
  have h := (Nat.log2_lt (show q+1 ≠ 0 by omega)).mp
    (show (q+1).log2 < (q+1).log2+1 by omega)
  have h' := Nat.log2_le_self (q+1)
  unfold wireWidth
  omega

theorem wire_address (q b i k : Nat) (hk : k<b+12) :
    (rowStart q b i+k-(q+1))/(b+12)=i ∧
    (rowStart q b i+k-(q+1))%(b+12)=k := by
  have he : rowStart q b i+k-(q+1)=k+i*(b+12) := by unfold rowStart; omega
  rw [he,Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
  simp [Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk]

theorem action_address (b a k : Nat) (ha:a<6) (hk:k<2) :
    b≤b+2*a+k ∧ b+2*a+k<b+12 ∧
    (b+2*a+k-b)/2=a ∧ (b+2*a+k-b)%2=k := by omega

def compiledQ (q : Nat) := 1018433*q+139
theorem compiled_code_polynomial (q : Nat) :
    codeLen (compiledQ q) (wireWidth (compiledQ q)) ≤
      42000000000000 * (q+2)*(q+2) := by
  have h := length_bound (compiledQ q) (wireWidth (compiledQ q)) (wire_width (compiledQ q) 0 (by omega)).2
  have h2 : compiledQ q+14 ≤ 1018433*(q+2) := by unfold compiledQ; omega
  have hh := Nat.mul_le_mul_left 40 (Nat.mul_le_mul h2 h2)
  have c : 40*1018433*1018433≤42000000000000 := by decide
  have hconst := Nat.mul_le_mul_right (q+2) (Nat.mul_le_mul_right (q+2) c)
  calc
    _ ≤ 40*(compiledQ q+14)*(compiledQ q+14) := h
    _ = 40*((compiledQ q+14)*(compiledQ q+14)) := Nat.mul_assoc .. 
    _ ≤ 40*((1018433*(q+2))*(1018433*(q+2))) := hh
    _ = (40*1018433*1018433)*(q+2)*(q+2) := by ac_rfl
    _ ≤ _ := hconst
-- A3326 expanded payload excludes the unique physical left sentinel.
def expandedBound (q : Nat) := 72*q*(q+7)

theorem expanded_payload_polynomial (q : Nat) :
    expandedBound (compiledQ q)+1 ≤ 76000000000000*(q+2)*(q+2) := by
  have h2 : compiledQ q+7 ≤ 1018433*(q+2) := by unfold compiledQ; omega
  have h1 : compiledQ q ≤ 1018433*(q+2) := by omega
  have hh := Nat.mul_le_mul_left 72 (Nat.mul_le_mul h1 h2)
  have cc : 72*1018433*1018433+1≤76000000000000 := by decide
  have hconst := Nat.mul_le_mul_right (q+2) (Nat.mul_le_mul_right (q+2) cc)
  have heq : 72*((1018433*(q+2))*(1018433*(q+2))) =
      (72*1018433*1018433)*(q+2)*(q+2) := by ac_rfl
  rw [heq] at hh
  have hsmall : 1≤(q+2)*(q+2) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have heq' : (72*1018433*1018433+1)*(q+2)*(q+2) =
      (72*1018433*1018433)*(q+2)*(q+2)+(q+2)*(q+2) := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [heq'] at hconst
  unfold expandedBound
  rw [Nat.mul_assoc]
  omega

theorem index_absorption (q n payload idx : Nat)
    (hp : payload ≤ expandedBound (compiledQ q))
    (hi : idx < 2^(payload+1)) :
    idx ≤ (n+2)^(76000000000000*(q+2)*(q+2)) := by
  have h := expanded_payload_polynomial q
  exact Nat.le_trans (Nat.le_of_lt hi)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show payload+1≤_ by omega))
      (Nat.pow_le_pow_left (by omega) _))

#print axioms expanded_payload_polynomial
#print axioms index_absorption
#print axioms compiled_code_polynomial

#print axioms wrapper_offset
#print axioms wire_width
#print axioms wire_address
#print axioms action_address
#print axioms core_bounded
#print axioms core_decode
#print axioms row_bounded
#print axioms row_decode
#print axioms row_bit_bounded
#print axioms row_disjoint
#print axioms length_bound
end Rect3345
