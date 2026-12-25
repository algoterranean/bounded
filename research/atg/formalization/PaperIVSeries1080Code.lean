import PaperIVSeries1080CandidateSound

namespace ATG.PaperIVSeries1080.Candidate
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079
open PaperI.NativeFormula PaperI.Native

/-- Literal flat dense word: q initial bits, q² bulk entries in row-major
order, q final bits, then a genuine terminal marker. -/
def packedCode (q : Nat) (u : Nat→Bool) (M : Nat→Nat→Bool) (v : Nat→Bool) : List Bool :=
  mark (List.ofFn fun i : Fin (codeArea q)=>
    if i.val<q then u i.val
    else if i.val<q+q*q then M ((i.val-q)/q) ((i.val-q)%q)
    else v (i.val-(q+q*q)))

theorem packed_valid (q : Nat) (hq : 0<q) (u Mv : Nat→Bool) (M : Nat→Nat→Bool) :
    cvalid q (packedCode q u M Mv) := by
  unfold cvalid packedCode
  simp [mark,bitAt,hq]

theorem packed_raw_read (q : Nat) (u v : Nat→Bool) (M : Nat→Nat→Bool)
    (i : Nat) (hi : i<codeArea q) :
    bitAt (packedCode q u M v) i ↔
    (if i<q then u i else if i<q+q*q then M ((i-q)/q) ((i-q)%q) else v (i-(q+q*q)))=true := by
  unfold packedCode bitAt
  simp [mark,List.getD_eq_getElem?_getD,List.getElem?_append_left,hi,List.getElem?_ofFn]

theorem packed_left (q : Nat) (u v : Nat→Bool) (M : Nat→Nat→Bool)
    (j : Nat) (hj : j<q) : left (packedCode q u M v) j ↔ u j=true := by
  unfold left
  rw [packed_raw_read q u v M j (by unfold codeArea;omega)]
  simp [hj]

theorem packed_bulk (q : Nat) (hq : 0<q) (u v : Nat→Bool) (M : Nat→Nat→Bool)
    (i j : Nat) (hi : i<q) (hj : j<q) :
    bulk (packedCode q u M v) q i j ↔ M i j=true := by
  unfold bulk
  have hm : i*q+j<q*q := by
    have h1 := Nat.mul_le_mul_right q (by omega : i+1≤q)
    rw [Nat.add_mul,one_mul] at h1
    omega
  rw [packed_raw_read q u v M _ (by unfold codeArea;omega)]
  simp only [show ¬q+i*q+j<q by omega,show q+i*q+j<q+q*q by omega,if_false,if_true]
  have hsub : q+i*q+j-q=i*q+j := by omega
  rw [hsub,mul_comm i q,add_comm (q*i) j,Nat.add_mul_div_left _ _ hq,
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,zero_add]

theorem packed_right (q : Nat) (u v : Nat→Bool) (M : Nat→Nat→Bool)
    (j : Nat) (hj : j<q) :
    right (packedCode q u M v) q j ↔ v j=true := by
  unfold right
  rw [packed_raw_read _ _ _ _ _ (by unfold codeArea;omega)]
  simp only [show ¬q+q*q+j<q by omega,show ¬q+q*q+j<q+q*q by omega,if_false]
  rw [show q+q*q+j-(q+q*q)=j by omega]

def cycleCode (p q : Nat) : List Bool :=
  packedCode q (fun i=>i==0) (fun i j=>(i+1)%q==j) (fun i=>ratWord p q i==1)

theorem cycleCode_valid (p q : Nat) (hq : 0<q) : cvalid q (cycleCode p q) :=
  packed_valid q hq _ _ _

/-- The exact literal code decodes to the prescribed cycle and period
table, with no sparse-code convention. Each entry is checked. -/
theorem cycleCode_decode (p q : Nat) (hq : 0<q) (hp : p≤q) :
    leftMatrix q (cycleCode p q)=cycleRow q 0 ∧
    bulkMatrix q (cycleCode p q)=cycleTransition q ∧
    rightMatrix q (cycleCode p q)=cycleLabels q (fun i=>(ratWord p q i.val:F₂)) := by
  constructor
  · ext i j
    change fieldBit (left (cycleCode p q) j.val)=if j.val=0%q then 1 else 0
    unfold cycleCode
    rw [fieldBit_iff (packed_left _ _ _ _ _ j.isLt)]
    simp [fieldBit]
  constructor
  · ext i j
    change fieldBit (bulk (cycleCode p q) q i.val j.val)=if (i.val+1)%q=j.val then 1 else 0
    unfold cycleCode
    rw [fieldBit_iff (packed_bulk _ hq _ _ _ _ _ i.isLt j.isLt)]
    simp [fieldBit]
  · ext i j
    change fieldBit (right (cycleCode p q) q i.val)=(ratWord p q i.val:F₂)
    unfold cycleCode
    rw [fieldBit_iff (packed_right _ _ _ _ _ i.isLt)]
    have hb := ratWord_bit p q i.val hq hp
    have he : ratWord p q i.val=0∨ratWord p q i.val=1 := by omega
    rcases he with h|h <;> simp [h,fieldBit]

end ATG.PaperIVSeries1080.Candidate
