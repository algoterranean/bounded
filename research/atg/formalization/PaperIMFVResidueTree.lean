import PaperIMFVPerfectHeap

/-! Actual perfect monotone residue tree. Four OR slots (two OR levels)
followed by one AND level; unused slots are full zero subtrees. This is
the manuscript construction with B=4, separately fixed q=2 or q=3. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
set_option maxHeartbeats 2000000

def prefixBit (X : Bits) (j i : Nat) : Nat := if i<j ∧ X.getD i false=true then 1 else 0

def intervalSum (X : Bits) (j : Nat) : Nat→Nat→Nat
  | 0,l=>prefixBit X j l
  | h+1,l=>intervalSum X j h l+intervalSum X j h (l+2^h)

def residueTree (q : Nat) (X : Bits) (j : Nat) : (h : Nat)→Nat→Nat→Perfect (3*h)
  | 0,l,k=>.leaf (decide (prefixBit X j l%q=k))
  | h+1,l,k=>
    let slot (r : Nat) : Perfect (3*h+1) :=
      if r<q then .gate true (residueTree q X j h l r)
        (residueTree q X j h (l+2^h) ((k+q-r)%q))
      else uniform (3*h+1) false
    .gate false (.gate false (slot 0) (slot 1)) (.gate false (slot 2) (slot 3))

theorem residue_slot_value (q k x y r : Nat) (hq:q=2∨q=3) (hk:k<q) (hr:r<q) :
    (x%q=r ∧ y%q=(k+q-r)%q)↔(x+y)%q=k∧x%q=r := by
  have hq0:0<q := by omega
  have hx:=Nat.mod_lt x hq0
  have hy:=Nat.mod_lt y hq0
  rw [Nat.add_mod x y q]
  rcases hq with rfl|rfl <;> omega

theorem residueTree_value (q : Nat) (hq:q=2∨q=3) (X : Bits) (j h l k : Nat) (hk:k<q) :
    treeValue (residueTree q X j h l k)=true ↔ intervalSum X j h l%q=k := by
  induction h generalizing l k with
  | zero=>simp [residueTree,treeValue,intervalSum]
  | succ h ih=>
    have hq0:0<q := by omega
    have hslot (r : Nat) :
      treeValue (if r<q then .gate true (residueTree q X j h l r)
        (residueTree q X j h (l+2^h) ((k+q-r)%q)) else uniform (3*h+1) false)=true ↔
        r<q∧(intervalSum X j h l%q=r∧intervalSum X j h (l+2^h)%q=(k+q-r)%q) := by
      by_cases hr:r<q
      · rw [if_pos hr]
        simp only [treeValue,if_true,Bool.and_eq_true,hr,true_and]
        rw [ih l r hr,ih (l+2^h) _ (Nat.mod_lt _ hq0)]
      · simp [hr,uniform_value]
    let slot (r : Nat) : Perfect (3*h+1) :=
      if r<q then .gate true (residueTree q X j h l r)
        (residueTree q X j h (l+2^h) ((k+q-r)%q)) else uniform (3*h+1) false
    change ((treeValue (slot 0)||treeValue (slot 1))||(treeValue (slot 2)||treeValue (slot 3)))=true↔
      (intervalSum X j h l+intervalSum X j h (l+2^h))%q=k
    simp only [Bool.or_eq_true,slot,hslot]
    have hmod:intervalSum X j h l%q<q := Nat.mod_lt _ hq0
    constructor
    · rintro ((⟨hr,h⟩|⟨hr,h⟩)|⟨hr,h⟩|⟨hr,h⟩)
      all_goals exact ((residue_slot_value q k _ _ _ hq hk hr).mp h).1
    · intro hk'
      have hh:intervalSum X j h l%q=0∨intervalSum X j h l%q=1∨intervalSum X j h l%q=2∨intervalSum X j h l%q=3 := by omega
      rcases hh with hh|hh|hh|hh
      · exact Or.inl (Or.inl ⟨by omega,(residue_slot_value q k _ _ 0 hq hk (by omega)).mpr ⟨hk',hh⟩⟩)
      · exact Or.inl (Or.inr ⟨by omega,(residue_slot_value q k _ _ 1 hq hk (by omega)).mpr ⟨hk',hh⟩⟩)
      · exact Or.inr (Or.inl ⟨by omega,(residue_slot_value q k _ _ 2 hq hk (by omega)).mpr ⟨hk',hh⟩⟩)
      · omega

/-- One genuine changed bit in a prefix affects exactly intervals
containing j. This does not compute a missing prefix array. -/
theorem intervalSum_change (X : Bits) (j h l : Nat) :
    intervalSum X (j+1) h l=intervalSum X j h l+
      (if l≤j∧j<l+2^h then prefixBit X (j+1) j else 0) := by
  induction h generalizing l with
  | zero=>
    simp [intervalSum,prefixBit]
    by_cases h:l=j
    · subst l; simp
    · have he:l<j+1↔l<j := by omega
      have hn:¬(l≤j∧j<l+1) := by omega
      simp [he,hn]
  | succ h ih=>
    simp only [intervalSum]
    rw [ih l,ih (l+2^h),pow_succ]
    by_cases h1:l≤j∧j<l+2^h <;> by_cases h2:l+2^h≤j∧j<l+2^h+2^h
    · omega
    · have hh:l≤j∧j<l+2^h*2 := by omega
      rw [if_pos h1,if_neg h2,if_pos hh];omega
    · have hh:l≤j∧j<l+2^h*2 := by omega
      rw [if_neg h1,if_pos h2,if_pos hh];omega
    · have hh:¬(l≤j∧j<l+2^h*2) := by omega
      rw [if_neg h1,if_neg h2,if_neg hh];omega

theorem intervalSum_zero (X : Bits) (h l : Nat) : intervalSum X 0 h l=0 := by
  induction h generalizing l with
  | zero=>simp [intervalSum,prefixBit]
  | succ h ih=>simp [intervalSum,ih]

#print axioms residue_slot_value
#print axioms residueTree_value
#print axioms intervalSum_change
#print axioms intervalSum_zero
end
end PaperI.MFV
