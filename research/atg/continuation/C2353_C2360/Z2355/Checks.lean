import Init
namespace Z2355

def permitted (n : Nat) (K : Nat→Nat) (D : Nat→Prop) :=
    ∀ s, s<n → D s → K s < K n

theorem discoveredBlocks (n s : Nat) (K : Nat→Nat) (D : Nat→Prop)
    (hs : s<n) (hd : D s) (hk : K n≤K s) :
    ¬ permitted n K D := by
  intro h
  exact Nat.not_lt_of_le hk (h s hs hd)

theorem trueRecordPermits (n : Nat) (K : Nat→Nat) (S D : Nat→Prop)
    (subset : ∀ s, D s→S s)
    (record : ∀ s, s<n→S s→K s<K n) : permitted n K D :=
  fun s hs hd => record s hs (subset s hd)

def firstHit (h : Nat→Bool) (i : Nat) :=
    h i = true ∧ ∀ j, j<i→h j=false
theorem stableFirstHit (h h' : Nat→Bool) (i : Nat)
    (hit : firstHit h i)
    (stable : ∀ j, j≤i→h' j=h j) : firstHit h' i := by
  refine ⟨?_,?_⟩
  · rw [stable i (Nat.le_refl i)]; exact hit.1
  · intro j hj
    rw [stable j (Nat.le_of_lt hj)]
    exact hit.2 j hj

theorem fixedNoStop (N : Nat) (h h' : Nat→Bool)
    (old : ∀ j, j<N→h j=false) (new : ∀ j, j<N→h' j=false) :
    (∀ j, j<N→h j=h' j) := by
  intro j hj
  rw [old j hj,new j hj]

theorem candidateAdviceCharge (a b c : Nat) (ha : a≤c) (hb : b≤c) :
    a+b≤2*c := by omega

theorem validNoConflict (checked no : Bool) (h : no=true → checked=false)
    (hn : no=true) : checked=false := h hn

#print axioms discoveredBlocks
#print axioms trueRecordPermits
#print axioms stableFirstHit
#print axioms fixedNoStop
#print axioms candidateAdviceCharge
#print axioms validNoConflict
end Z2355
