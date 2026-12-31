import Std
namespace ATG.Ordinal3348

/-- Literal five-work scan ordinal, same order as native scan_index. -/
def scan (s a b c d e f : Nat) : Nat :=
  243*(4*s+a)+81*b+27*c+9*d+3*e+f

theorem scan_bound (q s a b c d e f:Nat)
    (hs:s<q)(ha:a<4)(hb:b<3)(hc:c<3)(hd:d<3)(he:e<3)(hf:f<3):
    scan s a b c d e f < 972*q := by unfold scan; omega

theorem scan_injective (s a b c d e f s' a' b' c' d' e' f':Nat)
    (ha:a<4)(hb:b<3)(hc:c<3)(hd:d<3)(he:e<3)(hf:f<3)
    (ha':a'<4)(hb':b'<3)(hc':c'<3)(hd':d'<3)(he':e'<3)(hf':f'<3)
    (h:scan s a b c d e f = scan s' a' b' c' d' e' f'):
    s=s' ∧ a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' := by
  unfold scan at h
  omega

def readSlot (s i t : Nat) : Nat := 121*s+(3^i-1)/2+t

theorem read_slot_bound (q s i t : Nat)(hs:s<q)(hi:i<5)(ht:t<3^i):
    readSlot s i t <121*q := by
  have hh:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [readSlot] at * <;> omega

theorem read_slot_extend (s i t b : Nat)(hi:i<4)(ht:t<3^i)(hb:b<3):
    3*t+b<3^(i+1) ∧ readSlot s (i+1) (3*t+b)<121*(s+1) := by
  constructor
  · rw [Nat.pow_succ]; omega
  · apply read_slot_bound (s+1) s (i+1) (3*t+b) (by omega) (by omega)
    rw [Nat.pow_succ]; omega

def writeSlot (rid i : Nat) : Nat := 5*rid+i

theorem write_slot_inverse(rid i:Nat)(hi:i<5):
    writeSlot rid i / 5 = rid ∧ writeSlot rid i % 5 = i := by
  unfold writeSlot; omega

theorem write_slot_bound (q rid i:Nat)(hr:rid<972*q)(hi:i<5):
    writeSlot rid i<4860*q := by unfold writeSlot; omega

/-- The exact block populations in indexed_kernel.names, excluding
    the outer three side flags, arrival and cleanup. -/
def oldCount (q:Nat):Nat :=
  let r:=121*q; let w:=4860*q; let c:=243*q; let u:=972*q
  17+q+q+15*q+r+c+1+r+c+15*r+r+r+r+2*r+w+15*w+w+w+w+w+w+30*w+15*w+w+w+w+u

def coreCount(q:Nat):Nat := 3*oldCount q+2*(q+2)+14

theorem old_count_exact(q:Nat):oldCount q=339477*q+18:=by
  simp [oldCount]; omega

theorem core_count_exact(q:Nat):coreCount q=1018433*q+72:=by
  rw [coreCount,old_count_exact];omega

def fieldAddr (q dwidth rid field : Nat) : Nat :=
  q+1+rid*(dwidth+22)+dwidth+2*field

/-- Each literal two-bit action is wholly before the next source row. -/
theorem field_inside (q dwidth rid j:Nat)(hj:j<11):
    fieldAddr q dwidth rid j+1 < q+1+(rid+1)*(dwidth+22) := by
  unfold fieldAddr;rw [Nat.add_mul];omega

theorem window_order (q dwidth rid rid' j:Nat)
    (hr:rid<rid')(hj:j<11):
    fieldAddr q dwidth rid j+1 < q+1+rid'*(dwidth+22) := by
  have hm:rid+1≤rid':=by omega
  have hh:=Nat.mul_le_mul_right (dwidth+22) hm
  have h:=field_inside q dwidth rid j hj
  omega

/-- Packed grid's old flag is physical offset 3*i+3 in a 15-cell column. -/
def flagAddr(col track:Nat):Nat:=1+15*col+3*track+2

theorem right_flag(col track:Nat):flagAddr (col+1) track=flagAddr col track+15:=by
  unfold flagAddr;omega

theorem left_flag(col track:Nat)(hc:0<col):
    flagAddr col track-15=flagAddr (col-1) track:=by unfold flagAddr;omega

theorem clamp_flag(track:Nat)(ht:track<5):
    flagAddr 0 track=3*track+3 ∧ flagAddr 0 track≤15:=by
  unfold flagAddr;omega

#print axioms scan_bound
#print axioms scan_injective
#print axioms read_slot_bound
#print axioms read_slot_extend
#print axioms write_slot_inverse
#print axioms write_slot_bound
#print axioms old_count_exact
#print axioms core_count_exact
#print axioms field_inside
#print axioms window_order
end ATG.Ordinal3348
