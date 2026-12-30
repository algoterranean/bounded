import Std
namespace G1852

structure Intv where
  lo : Nat
  hi : Nat
  valid : lo ≤ hi

def Inside (J : Intv) (i : Nat) : Prop := J.lo ≤ i ∧ i ≤ J.hi
def Included (J I : Intv) : Prop := I.lo ≤ J.lo ∧ J.hi ≤ I.hi
def Overlap (I J : Intv) : Prop := ∃ i, Inside I i ∧ Inside J i

def Known (J : Intv) (i : Nat) : Bool → Prop
  | true => i ≤ J.lo
  | false => J.hi < i

def Compatible (I J : Intv) : Prop :=
  ∀ i, ¬ (Known I i true ∧ Known J i false) ∧ ¬ (Known I i false ∧ Known J i true)

theorem exterior_subset (I J : Intv) (sub : Included J I) (i : Nat) (s : Bool) :
    Known I i s → Known J i s := by
  rcases sub with ⟨hl,hr⟩
  cases s <;> simp only [Known]
  · exact fun h => Nat.lt_of_le_of_lt hr h
  · exact fun h => Nat.le_trans h hl

theorem known_subset_converse (I J : Intv)
    (sub : ∀ i s, Known I i s → Known J i s) : Included J I := by
  refine ⟨sub I.lo true (show Known I I.lo true from Nat.le_refl _), ?_⟩
  have h : Known J (I.hi+1) false := sub (I.hi+1) false (show Known I (I.hi+1) false from by simp [Known])
  simp [Known] at h
  omega

theorem exterior_compatible (I J : Intv) : Compatible I J ↔ Overlap I J := by
  constructor
  · intro h
    have h1 : I.lo ≤ J.hi := by
      apply Classical.byContradiction
      intro hn
      have hI : Known I I.lo true := Nat.le_refl _
      have hJ : Known J I.lo false := by simp only [Known]; omega
      exact (h I.lo).1 ⟨hI,hJ⟩
    have h2 : J.lo ≤ I.hi := by
      apply Classical.byContradiction
      intro hn
      have hJ : Known J J.lo true := Nat.le_refl _
      have hI : Known I J.lo false := by simp only [Known]; omega
      exact (h J.lo).2 ⟨hI,hJ⟩
    exact ⟨max I.lo J.lo, ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨I.valid,h2⟩⟩,
      ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨h1,J.valid⟩⟩⟩
  · rintro ⟨k,hI,hJ⟩ i
    rcases hI with ⟨iL,iH⟩
    rcases hJ with ⟨jL,jH⟩
    constructor <;> simp only [Known] <;> omega

def singleton (i : Nat) : Intv := ⟨i,i,Nat.le_refl _⟩
def ReadPos (N : Intv → Prop) (J : Intv) : Prop := ∃ I, N I ∧ Included J I
def ReadNeg (N : Intv → Prop) (J : Intv) : Prop := ¬ ∃ I, N I ∧ Overlap I J

theorem read_pos_exact (N : Intv → Prop)
    (hered : ∀ I J, N I → Included J I → N J) (J : Intv) : ReadPos N J ↔ N J := by
  constructor
  · rintro ⟨I,h,sub⟩; exact hered _ _ h sub
  · intro h; exact ⟨J,h,⟨Nat.le_refl _,Nat.le_refl _⟩⟩

theorem read_neg_exact (N : Intv → Prop) (c : Nat → Prop)
    (sound : ∀ I i, N I → Inside I i → ¬ c i)
    (single : ∀ i, ¬ c i → N (singleton i)) (J : Intv) :
    ReadNeg N J ↔ ∀ i, Inside J i → c i := by
  classical
  constructor
  · intro h i hj
    apply Classical.byContradiction
    intro hc
    exact h ⟨singleton i, single i hc, ⟨i, ⟨Nat.le_refl _,Nat.le_refl _⟩, hj⟩⟩
  · intro h hn
    rcases hn with ⟨I,nI,i,hI,hJ⟩
    exact sound I i nI hI (h i hJ)

theorem double_readout (N' : Intv → Prop) (c : Nat → Prop)
    (herit' : ∀ I J, N' I → Included J I → N' J)
    (nextNeg : ∀ J, N' J ↔ ∀ i, Inside J i → c i)
    (nextSound : ∀ I i, N' I → Inside I i → ¬ (¬ c i))
    (nextSingle : ∀ i, ¬ (¬ c i) → N' (singleton i)) (J : Intv) :
    (ReadPos N' J ↔ ∀ i, Inside J i → c i) ∧
    (ReadNeg N' J ↔ ∀ i, Inside J i → ¬ c i) := by
  exact ⟨(read_pos_exact N' herit' J).trans (nextNeg J),
    read_neg_exact N' (fun i => ¬ c i) nextSound nextSingle J⟩

theorem constant_adjacent (c : Nat → Bool) (a d : Nat)
    (adj : ∀ i, a ≤ i → i < a+d → c i = c (i+1)) : c a = c (a+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : c a = c (a+d) := ih (fun i h1 h2 => adj i h1 (by omega))
    exact h1.trans (adj (a+d) (by omega) (by omega))

#print axioms exterior_subset
#print axioms known_subset_converse
#print axioms exterior_compatible
#print axioms read_pos_exact
#print axioms read_neg_exact
#print axioms double_readout
#print axioms constant_adjacent
end G1852
