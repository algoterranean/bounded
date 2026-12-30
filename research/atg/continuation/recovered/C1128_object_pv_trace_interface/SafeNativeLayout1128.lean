import Lean
namespace SafeNativeLayout1128

-- Exact original search rectangle (PaperIRankFormula.dynRowSize .search).
structure Layout where
 q : Nat
 b : Nat
 n : Nat
 T : Nat
 deriving Repr

def rankArea (L : Layout) : Nat := (L.q+2)*L.b
def headBase (L : Layout) : Nat := L.q+2+(L.n+2)
def cellBase (L : Layout) : Nat := headBase L+2*(L.T+1)
def outBase (L : Layout) : Nat := cellBase L+4*(L.T+1)
def rowWidth (L : Layout) : Nat := outBase L+2*(L.T+1)
def rowBase (L : Layout) (i : Nat) : Nat := rankArea L+i*rowWidth L
def area (L : Layout) : Nat := rankArea L+(L.T+1)*rowWidth L
def physicalLength (L : Layout) : Nat := area L+1
def revAddr (L : Layout) (i : Nat) : Nat := area L-i

def stateBit (L : Layout) (s : Nat) : Nat := s
def inputBit (L : Layout) (h : Nat) : Nat := L.q+2+h
def headBit (L : Layout) (j h : Nat) : Nat := headBase L+j*(L.T+1)+h
def cellBit (L : Layout) (j x a : Nat) : Nat := cellBase L+2*(j*(L.T+1)+x)+a
def outLenBit (L : Layout) (l : Nat) : Nat := outBase L+l
def outDataBit (L : Layout) (x : Nat) : Nat := outBase L+(L.T+1)+x
def rankBit (L : Layout) (r j : Nat) : Nat := r*L.b+j

theorem rowWidth_exact (L : Layout) : rowWidth L=L.q+2+(L.n+2)+8*(L.T+1) := by
  simp [rowWidth,outBase,cellBase,headBase]; omega

theorem rowWidth_pos (L : Layout) : 0<rowWidth L := by
  rw [rowWidth_exact]; omega

theorem state_range (L : Layout) (s : Nat) (h : s≤L.q+1) :
 stateBit L s<rowWidth L := by rw [rowWidth_exact];simp [stateBit];omega

theorem input_range (L : Layout) (s : Nat) (h : s≤L.n+1) :
 inputBit L s<rowWidth L := by rw [rowWidth_exact];simp [inputBit];omega

theorem head_range (L : Layout) (j h : Nat) (hj:j<2) (hh:h≤L.T) :
 headBit L j h<rowWidth L := by
  rw [rowWidth_exact]
  unfold headBit headBase
  have he : j=0∨j=1:=by omega
  rcases he with rfl|rfl <;> simp <;> omega

theorem cell_range (L : Layout) (j x a : Nat) (hj:j<2) (hx:x≤L.T) (ha:a<2) :
 cellBit L j x a<rowWidth L := by
  rw [rowWidth_exact]
  unfold cellBit cellBase headBase
  have he : j=0∨j=1:=by omega
  rcases he with rfl|rfl <;> simp <;> omega

theorem outLen_range (L : Layout) (l : Nat) (hl:l≤L.T) :
 outLenBit L l<rowWidth L := by rw [rowWidth_exact];unfold outLenBit outBase cellBase headBase;omega

theorem outData_range (L : Layout) (x : Nat) (hx:x≤L.T) :
 outDataBit L x<rowWidth L := by rw [rowWidth_exact];unfold outDataBit outBase cellBase headBase;omega

theorem rank_range (L : Layout) (r j : Nat) (hr:r≤L.q+1) (hj:j<L.b) :
 rankBit L r j<rankArea L := by
  unfold rankBit rankArea
  have hh:=Nat.mul_le_mul_right L.b (show r+1≤L.q+2 by omega)
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

theorem row_end_le (L : Layout) (i : Nat) (hi:i≤L.T) :
 rowBase L i+rowWidth L≤area L := by
  unfold rowBase area
  have hh:=Nat.mul_le_mul_right (rowWidth L) (show i+1≤L.T+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

theorem row_bit_in_area (L : Layout) (i j : Nat) (hi:i≤L.T) (hj:j<rowWidth L) :
 rowBase L i+j<area L := by
  have hh:=row_end_le L i hi
  omega

theorem previous_before_current (L : Layout) (i j k : Nat) (hk:k<rowWidth L) :
 rowBase L i+k<rowBase L (i+1)+j := by
  unfold rowBase
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem rank_before_row (L : Layout) (i j r k : Nat) (hr:r≤L.q+1) (hk:k<L.b) :
 rankBit L r k<rowBase L i+j := by
  have hh:=rank_range L r k hr hk
  unfold rowBase
  omega

-- Jeřábek Def. 4.1 permits reads only t>i, i.e. higher physical
-- bit indices. Reversing chronology makes *every* previous-row read safe.
theorem reverse_previous_safe (L : Layout) (i j k : Nat)
 (hi:i<L.T) (hj:j<rowWidth L) (hk:k<rowWidth L) :
 revAddr L (rowBase L (i+1)+j)<revAddr L (rowBase L i+k) := by
  have ha:=row_bit_in_area L (i+1) j (by omega) hj
  have hp:=previous_before_current L i j k hk
  unfold revAddr
  omega

theorem reverse_rank_safe (L : Layout) (i j r k : Nat)
 (hi:i≤L.T) (hj:j<rowWidth L) (hr:r≤L.q+1) (hk:k<L.b) :
 revAddr L (rowBase L i+j)<revAddr L (rankBit L r k) := by
  have ha:=row_bit_in_area L i j hi hj
  have hp:=rank_before_row L i j r k hr hk
  unfold revAddr
  omega

theorem reverse_twice (L : Layout) (a : Nat) (ha:a≤area L) :
 revAddr L (revAddr L a)=a := by unfold revAddr;omega

-- Explicit conditional-formula replacement: each old-row read can be
-- guarded by the safe higher-address test, with no change on a legal row.
def guardedRead (read : Nat→Bool) (i t : Nat) : Bool :=
 decide (i<t) && read t

theorem guarded_previous_exact (L : Layout) (read : Nat→Bool) (i j k : Nat)
 (hi:i<L.T) (hj:j<rowWidth L) (hk:k<rowWidth L) :
 guardedRead read (revAddr L (rowBase L (i+1)+j)) (revAddr L (rowBase L i+k)) =
 read (revAddr L (rowBase L i+k)) := by
  simp [guardedRead,reverse_previous_safe L i j k hi hj hk]

theorem guarded_rank_exact (L : Layout) (read : Nat→Bool) (i j r k : Nat)
 (hi:i≤L.T) (hj:j<rowWidth L) (hr:r≤L.q+1) (hk:k<L.b) :
 guardedRead read (revAddr L (rowBase L i+j)) (revAddr L (rankBit L r k)) =
 read (revAddr L (rankBit L r k)) := by
  simp [guardedRead,reverse_rank_safe L i j r k hi hj hr hk]

-- Numeric metadata bounds use the exact original lowerMetadataBound,
-- not an invented bounded existential stronger than the literal one.
def pow (a d : Nat) := a^d
theorem metadata_bound (s E Z Y q b n T l m : Nat)
 (hE:q≤E+1) (hb:b≤q+2) (hn:2*n+m+2=Y) (hT:T=(n+2)^s) (hl:l≤T) :
 let B:=(E+Z+Y+2)^(s+2)
 q≤B ∧ b≤B ∧ n≤B ∧ T≤B ∧ l≤B ∧ m≤B := by
  let A:=E+Z+Y+2
  let B:=A^(s+2)
  have hA:1≤A:=by dsimp [A];omega
  have hAb:A≤B:=by
    have h:=Nat.pow_le_pow_right hA (show 1≤s+2 by omega)
    simpa [B] using h
  have hnA:n+2≤A:=by dsimp [A];omega
  have hTA:T≤B:=by
    rw [hT]
    exact Nat.le_trans (Nat.pow_le_pow_left hnA s) (Nat.pow_le_pow_right hA (by omega))
  exact ⟨Nat.le_trans (by dsimp [A];omega) hAb,Nat.le_trans (by dsimp [A];omega) hAb,
    Nat.le_trans (by dsimp [A];omega) hAb,hTA,Nat.le_trans hl hTA,
    Nat.le_trans (by dsimp [A];omega) hAb⟩

-- Unit movement is applied to small numerical positions. These arithmetic
-- inequalities are precisely what the local checker needs for t<T.
def mv (x a : Nat) := x+a-1
def imv (n x a : Nat) := min (n+1) (mv x a)
def outNext (l act : Nat) := if act=0 then l else l+1

theorem work_move_bound (T i x a : Nat) (hi:i<T) (hx:x≤i) (ha:a≤2) :
 mv x a≤i+1 ∧ mv x a≤T := by unfold mv;omega

theorem input_move_bound (n x a : Nat) : imv n x a≤n+1 := Nat.min_le_left _ _

theorem output_bound (T i l a : Nat) (hi:i<T) (hl:l≤i) :
 outNext l a≤i+1 ∧ outNext l a≤T := by unfold outNext;split <;> omega

#print axioms rowWidth_exact
#print axioms rowWidth_pos
#print axioms state_range
#print axioms input_range
#print axioms head_range
#print axioms cell_range
#print axioms outLen_range
#print axioms outData_range
#print axioms rank_range
#print axioms row_end_le
#print axioms row_bit_in_area
#print axioms previous_before_current
#print axioms rank_before_row
#print axioms reverse_previous_safe
#print axioms reverse_rank_safe
#print axioms reverse_twice
#print axioms guarded_previous_exact
#print axioms guarded_rank_exact
#print axioms metadata_bound
#print axioms work_move_bound
#print axioms input_move_bound
#print axioms output_bound
end SafeNativeLayout1128
