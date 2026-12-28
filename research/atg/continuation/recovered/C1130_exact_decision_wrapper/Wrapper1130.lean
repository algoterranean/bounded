import PaperI
import DirectPhase1128
namespace Wrapper1130
open PaperI.Native

-- The phase embedding uses the actual Native Config and row layout.
def offsetConfig (c : Config) (off : Nat) : Config :=
  {c with state:=off+c.state}
def relocateRow (r : Row) (off srcQ verify reject : Nat) : Row :=
  {r with dest:=if r.dest<srcQ then off+r.dest else if r.dest=srcQ then verify else reject}

theorem relocate_actions (r : Row) (off srcQ verify reject : Nat) :
    (relocateRow r off srcQ verify reject).actions=r.actions := rfl

theorem relocate_legal (r : Row) (q off srcQ verify reject : Nat)
    (hr:rowOK .decision srcQ r=true) (hbound:off+srcQ≤q)
    (hv:verify≤q+1) (hn:reject≤q+1) :
    rowOK .decision q (relocateRow r off srcQ verify reject)=true := by
  obtain ⟨_,hlen,hact⟩:=(rowOK_iff _ _ _).mp hr
  apply (rowOK_iff _ _ _).mpr
  refine ⟨?_,hlen,hact⟩
  unfold relocateRow
  dsimp
  split
  · omega
  · split <;> omega

theorem apply_relocated_live (F : Bits) (c : Config) (r : Row) (off srcQ ver rej : Nat)
    (hd:r.dest<srcQ) :
    applyRow .decision F (offsetConfig c off) (relocateRow r off srcQ ver rej)=
      offsetConfig (applyRow .decision F c r) off := by
  simp [applyRow,offsetConfig,relocateRow,hd]

theorem apply_relocated_accept (F : Bits) (c : Config) (r : Row) (off srcQ ver rej : Nat)
    (hd:r.dest=srcQ) :
    applyRow .decision F (offsetConfig c off) (relocateRow r off srcQ ver rej)=
      {applyRow .decision F c r with state:=ver} := by
  simp [applyRow,offsetConfig,relocateRow,hd]

theorem apply_relocated_reject (F : Bits) (c : Config) (r : Row) (off srcQ ver rej : Nat)
    (hd:r.dest=srcQ+1) :
    applyRow .decision F (offsetConfig c off) (relocateRow r off srcQ ver rej)=
      {applyRow .decision F c r with state:=rej} := by
  simp [applyRow,offsetConfig,relocateRow,hd,show ¬srcQ+1<srcQ by omega]

-- Output tape data is represented by trits 0/1 between physical 2
-- sentinels. No second tape or unary width counter is needed.
def openOutput (H : Nat) (o : Bits) : List Nat :=
  (List.range (H+1)).map fun j =>
    if j=0 then 2 else if j≤o.length then (o.getD (j-1) false).toNat else 0
def sealedOutput (H : Nat) (o : Bits) : List Nat :=
  (openOutput H o).set (o.length+1) 2

theorem open_length (H : Nat) (o : Bits) : (openOutput H o).length=H+1 := by simp [openOutput]
theorem sealed_length (H : Nat) (o : Bits) : (sealedOutput H o).length=H+1 := by
  simp [sealedOutput,open_length]
theorem open_at (H : Nat) (o : Bits) (j : Nat) (hj:j≤H) :
  (openOutput H o).getD j 0=
    if j=0 then 2 else if j≤o.length then (o.getD (j-1) false).toNat else 0 := by
  simp [openOutput,List.getD_eq_getElem?_getD,show j<H+1 by omega]

theorem sealed_at (H : Nat) (o : Bits) (j : Nat) (h:o.length+1≤H) (hj:j≤H) :
  (sealedOutput H o).getD j 0=
    if j=o.length+1 then 2 else if j=0 then 2 else if j≤o.length then (o.getD (j-1) false).toNat else 0 := by
  rw [sealedOutput,one_cell_write (by rw [open_length];omega) (by rw [open_length];omega),open_at H o j hj]
  by_cases he:j=o.length+1
  · simp [he]
  · simp [he, Ne.symm he]

theorem sealed_left (H : Nat) (o : Bits) (h:o.length+1≤H) :
    (sealedOutput H o).getD 0 0=2 := by
  rw [sealed_at H o 0 h (by omega)]
  simp

theorem sealed_right (H : Nat) (o : Bits) (h:o.length+1≤H) :
    (sealedOutput H o).getD (o.length+1) 0=2 := by
  rw [sealed_at H o _ h h]
  simp

theorem sealed_data (H : Nat) (o : Bits) (r : Nat) (h:o.length+1≤H) (hr:0<r) (hle:r≤o.length) :
    (sealedOutput H o).getD r 0=(o.getD (r-1) false).toNat := by
  rw [sealed_at H o r h (by omega)]
  simp [show r≠o.length+1 by omega,show r≠0 by omega,hle]

theorem sealed_data_not_marker (H : Nat) (o : Bits) (r : Nat) (h:o.length+1≤H) (hr:0<r) (hle:r≤o.length) :
    (sealedOutput H o).getD r 0≠2 := by
  rw [sealed_data H o r h hr hle]
  cases o.getD (r-1) false <;> decide

theorem cap_test_exact (H : Nat) (o : Bits) (r : Nat) (h:o.length+1≤H) (hr:0<r) (hle:r≤o.length) :
    (sealedOutput H o).getD (r+1) 0=2 ↔ r=o.length := by
  constructor
  · intro hm
    by_cases he:r=o.length
    · exact he
    · exact False.elim (sealed_data_not_marker H o (r+1) h (by omega) (by omega) hm)
  · rintro rfl
    exact sealed_right H o h

-- If there are r strokes, the cursor physically reads name r-1.
theorem unary_name_exact (H : Nat) (o : Bits) (r : Nat) (h:o.length+1≤H) (hr:0<r) (hle:r≤o.length) :
    ((sealedOutput H o).getD r 0=1 ↔ o.getD (r-1) false=true) ∧
    ((sealedOutput H o).getD (r+1) 0=2 ↔ r-1+1=o.length) := by
  constructor
  · rw [sealed_data H o r h hr hle]
    cases o.getD (r-1) false <;> decide
  · rw [cap_test_exact H o r h hr hle]
    have he:r-1+1=r:=by omega
    rw [he]

theorem empty_output_exact (H : Nat) (o : Bits) (h:o.length+1≤H) :
    (sealedOutput H o).getD 1 0=2 ↔ o=[] := by
  constructor
  · intro hh
    cases o with
    | nil => rfl
    | cons x xs =>
      exfalso
      exact sealed_data_not_marker H (x::xs) 1 h (by omega) (by simp) hh
  · rintro rfl
    exact sealed_right H [] h

-- Native cursor operations: rewinding an interior data cursor cannot
-- encounter the opposite sentinel; each left step subtracts one.
theorem left_step (r : Nat) (h:0<r) : moveHead r 0=r-1 := by simp [moveHead]
theorem right_step (r : Nat) : moveHead r 2=r+1 := by simp [moveHead]
theorem stay_step (r : Nat) : moveHead r 1=r := by simp [moveHead]

def rewindIndex : Nat→Nat→Nat
 | h,0=>h
 | h,k+1=>moveHead (rewindIndex h k) 0
theorem rewind_exact (h k : Nat) : rewindIndex h k=h-k := by
  induction k with
  | zero => simp [rewindIndex]
  | succ k ih => simp [rewindIndex,ih,moveHead];omega

theorem rewind_no_early_marker (H : Nat) (o : Bits) (hcur k : Nat) (h:o.length+1≤H)
    (hc:hcur≤o.length) (hk:k<hcur) :
    (sealedOutput H o).getD (rewindIndex hcur k) 0≠2 := by
  rw [rewind_exact]
  exact sealed_data_not_marker H o _ h (by omega) (by omega)
theorem rewind_finishes (H : Nat) (o : Bits) (hcur : Nat) (h:o.length+1≤H) :
    (sealedOutput H o).getD (rewindIndex hcur hcur) 0=2 := by
  rw [rewind_exact,Nat.sub_self,sealed_left H o h]

-- Clock stage cost from the actual PaperIIPCMPolynomialClock source.
def stageTime (b L : Nat) := b*(2*L+2)+b*L+b+2
def elapsed (b : Nat) : Nat→Nat
 | 0=>2
 | i+1=>elapsed b i+stageTime b (b^i)
theorem stage_le (b L : Nat) (hb:2≤b) (hl:0<L) :
    stageTime b L≤7*(b*L) := by
  have h:=Nat.le_mul_of_pos_right b hl
  unfold stageTime
  rw [Nat.mul_add,show b*(2*L)=2*(b*L) by ac_rfl]
  omega

theorem elapsed_le (b s : Nat) (hb:2≤b) : elapsed b s≤2+7*s*b^s := by
  induction s with
  | zero => simp [elapsed]
  | succ s ih =>
    have h:=stage_le b (b^s) hb (Nat.pow_pos (by omega))
    have hp:=Nat.pow_le_pow_right (show 0<b by omega) (show s≤s+1 by omega)
    have hm:=Nat.mul_le_mul_left (7*s) hp
    have he : b*b^s=b^(s+1):=by rw [Nat.pow_succ,Nat.mul_comm]
    rw [he] at h
    rw [elapsed,show 7*(s+1)*b^(s+1)=7*s*b^(s+1)+7*b^(s+1) by
      rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]]
    omega

theorem coeff_le (s : Nat) : 7*s+2≤2^(s+4) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have hp:16≤2^(s+4):=by
      have :=Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 4≤s+4 by omega)
      simpa using this
    rw [show s+1+4=(s+4)+1 by omega,Nat.pow_succ]
    omega

theorem clock_bound (b s : Nat) (hb:2≤b) : elapsed b s≤b^(2*s+4) := by
  have h:=elapsed_le b s hb
  have hp:1≤b^s:=by have :=(Nat.pow_pos (show 0<b by omega) : 0<b^s);omega
  have hc:=Nat.le_trans (coeff_le s) (Nat.pow_le_pow_left hb (s+4))
  have hm:=Nat.mul_le_mul_right (b^s) hc
  rw [←Nat.pow_add,show s+4+s=2*s+4 by omega,Nat.add_mul] at hm
  omega

-- The postclock phase costs at most T source ticks, T+1 output rewind,
-- n+1 input rewind, n input reads, and at most n+O(1) cap/rewind overhead.
-- Use a deliberately generous fixed exponent, independent of source q.
def wrapperBudget (b s : Nat) := elapsed b s+2*(b^s)+5*b+20
theorem wrapper_bound (b s : Nat) (hb:2≤b) (hs:1≤s) :
    wrapperBudget b s≤b^(2*s+12) := by
  have hclock:=clock_bound b s hb
  let K:=b^(2*s+4)
  have hT:b^s≤K:=Nat.pow_le_pow_right (by omega) (by omega)
  have hbK:b≤K:=by
    have h:=Nat.pow_le_pow_right (show 0<b by omega) (show 1≤2*s+4 by omega)
    simpa [K] using h
  have h20:20≤20*K:=by have :=(Nat.pow_pos (show 0<b by omega) : 0<b^(2*s+4));dsimp [K];omega
  have h1:wrapperBudget b s≤28*K:=by unfold wrapperBudget;omega
  have h2:28≤b^8:=by
    have :=Nat.pow_le_pow_left hb 8
    omega
  have h3:=Nat.mul_le_mul_right K h2
  have h4 : b^8*K=b^(2*s+12):=by dsimp [K];rw [←Nat.pow_add];congr 1;omega
  exact Nat.le_trans h1 (h4 ▸ h3)

-- Actual literal capped clock certificate as defined in PaperI.lean.
theorem wrapper_clock_certificate (b s τ : Nat) (hb:2≤b) (hs:1≤s) (ht:1≤τ)
    (hle:τ≤wrapperBudget b s) :
    ∃ w, checkPackedClock b τ (2*s+12) w=true := by
  exact packedClock_exists (by omega) ht (Nat.le_trans hle (wrapper_bound b s hb hs))

#print axioms relocate_actions
#print axioms relocate_legal
#print axioms apply_relocated_live
#print axioms apply_relocated_accept
#print axioms apply_relocated_reject
#print axioms open_at
#print axioms sealed_at
#print axioms sealed_left
#print axioms sealed_right
#print axioms sealed_data
#print axioms sealed_data_not_marker
#print axioms cap_test_exact
#print axioms unary_name_exact
#print axioms empty_output_exact
#print axioms rewind_exact
#print axioms rewind_no_early_marker
#print axioms rewind_finishes
#print axioms stage_le
#print axioms elapsed_le
#print axioms coeff_le
#print axioms clock_bound
#print axioms wrapper_bound
#print axioms wrapper_clock_certificate
end Wrapper1130
