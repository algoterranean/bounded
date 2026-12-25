import PaperIMFVNumericWalk

/-! The complete state path of one residue leaf fits one bounded number.
Least-significant base-four digit is the final residue; high digit is
the initial residue. A second number records the selected input index.
The local constraints characterize their true final values. -/
namespace PaperI.MFV
noncomputable section
set_option maxHeartbeats 2000000

def walkState (q v : Nat) : Nat→Nat→Nat→Nat
  | 0,k,_=>k
  | h+1,k,i=>if i=h+1 then k else walkState q v h (nextResidue q k (pairDigit v h) (sideDigit v h)) i

theorem walkState_top (q v h k : Nat) : walkState q v h k h=k := by cases h <;> simp [walkState]

theorem walkState_bottom (q v h k : Nat) : walkState q v h k 0=walkResidue q v h k := by
  induction h generalizing k with
  | zero=>rfl
  | succ h ih=>simp [walkState,walkResidue,ih]

theorem walkState_step (q v h k i : Nat) (hi:i<h) :
    walkState q v h k i=
      nextResidue q (walkState q v h k (i+1)) (pairDigit v i) (sideDigit v i) := by
  induction h generalizing k with
  | zero=>omega
  | succ h ih=>
    by_cases he:i=h
    · subst i
      rw [walkState_top]
      rw [walkState,if_neg (by omega),walkState_top]
    · rw [walkState,if_neg (by omega),walkState,if_neg (by omega)]
      exact ih _ (by omega)

theorem walkState_bound (q v h k : Nat) (hq:0<q) (hk:k<q) (hw:legalWalk q v h)
    (i : Nat) (hi:i≤h) : walkState q v h k i<q := by
  induction h generalizing k with
  | zero=>exact hk
  | succ h ih=>
    rw [walkState]
    split
    · exact hk
    · apply ih
      · unfold nextResidue
        split
        · exact hw h (by omega)
        · exact Nat.mod_lt _ hq
      · intro j hj;exact hw j (by omega)
      · omega

def walkCode (q v h k : Nat) : Nat :=
  packedResidues h (fun i=>walkState q v h k i.val)

theorem walkCode_bound (q v h k : Nat) (hq:q=2∨q=3) (hk:k<q) (hw:legalWalk q v h) :
    walkCode q v h k<4*(2^h)^2 := by
  apply packedResidues_bound
  intro i
  have hs:=walkState_bound q v h k (by omega) hk hw i.val (by have := i.isLt;omega)
  omega

theorem walkCode_digit (q v h k : Nat) (hq:q=2∨q=3) (hk:k<q) (hw:legalWalk q v h) (i : Nat) (hi:i≤h) :
    walkCode q v h k/2^(2*i)%4=walkState q v h k i := by
  unfold walkCode
  exact packedResidues_digit h (fun i=>walkState q v h k i.val)
    (fun i=>by change walkState q v h k i.val<4; have hs:=walkState_bound q v h k (by omega) hk hw i.val (by have := i.isLt;omega);omega)
    ⟨i,by omega⟩

def WalkMetadata (q v h k L K : Nat) : Prop :=
  L<2^h ∧ K<4*(2^h)^2 ∧ K/2^(2*h)%4=k ∧
    ∀ i<h, pairDigit v i<q ∧ L/2^i%2=sideDigit v i ∧
      K/2^(2*i)%4=nextResidue q (K/2^(2*(i+1))%4) (pairDigit v i) (sideDigit v i)

theorem WalkMetadata_exists (q v h k : Nat) (hq:q=2∨q=3) (hk:k<q) (hw:legalWalk q v h) :
    WalkMetadata q v h k (walkIndex v h) (walkCode q v h k) := by
  refine ⟨walkIndex_bound _ _,walkCode_bound _ _ _ _ hq hk hw,?_,?_⟩
  · rw [walkCode_digit _ _ _ _ hq hk hw h (by omega),walkState_top]
  · intro i hi
    refine ⟨hw i hi,walkIndex_digit _ _ _ hi,?_⟩
    rw [walkCode_digit _ _ _ _ hq hk hw i (by omega),walkCode_digit _ _ _ _ hq hk hw (i+1) (by omega),walkState_step _ _ _ _ i hi]

theorem WalkMetadata_index (q v h k L K : Nat) (hm:WalkMetadata q v h k L K) :
    L=walkIndex v h := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<h
  · rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,(hm.2.2.2 i hi).2.1,walkIndex_digit _ _ _ hi]
  · have hL:L<2^i := hm.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hI:walkIndex v h<2^i := (walkIndex_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hL,Nat.testBit_lt_two_pow hI]

theorem WalkMetadata_state (q v h k L K : Nat) (hm:WalkMetadata q v h k L K)
    (i : Nat) (hi:i≤h) :
    K/2^(2*i)%4=walkState q v h k i := by
  -- Downward induction on distance from the actual high residue digit.
  suffices H:∀ d≤h,K/2^(2*(h-d))%4=walkState q v h k (h-d) by
    simpa [show h-(h-i)=i by omega] using H (h-i) (by omega)
  intro d hd
  induction d with
  | zero=>simp [walkState_top,hm.2.2.1]
  | succ d ih=>
    let j:=h-(d+1)
    have hj:j<h := by dsimp [j];omega
    have he:j+1=h-d := by dsimp [j];omega
    change K/2^(2*j)%4=walkState q v h k j
    rw [(hm.2.2.2 j hj).2.2,walkState_step _ _ _ _ j hj,he,ih (by omega)]

theorem WalkMetadata_final (q v h k L K : Nat) (hm:WalkMetadata q v h k L K) :
    legalWalk q v h ∧ L=walkIndex v h ∧ K%4=walkResidue q v h k := by
  refine ⟨fun i hi=>(hm.2.2.2 i hi).1,WalkMetadata_index _ _ _ _ _ _ hm,?_⟩
  have h0:=WalkMetadata_state _ _ _ _ _ _ hm 0 (Nat.zero_le _)
  simpa [walkState_bottom] using h0

#print axioms walkState_top
#print axioms walkState_bottom
#print axioms walkState_step
#print axioms walkState_bound
#print axioms walkCode_bound
#print axioms walkCode_digit
#print axioms WalkMetadata_exists
#print axioms WalkMetadata_index
#print axioms WalkMetadata_state
#print axioms WalkMetadata_final
end
end PaperI.MFV
