import Mathlib.Combinatorics.Enumerative.DyckWord

/- Exact symbolic enumeration of endpoint masks of the crossed-chain interval
   antichains in Paper III. This is the combinatorial cardinality step; native
   separation needed to identify masks with distinct theories is separate. -/
namespace ATG.PaperIIICatalan
open DyckStep

abbrev Pair := Bool × Bool

def lc (xs : List Pair) : Nat := xs.countP Prod.fst
def rc (xs : List Pair) : Nat := xs.countP Prod.snd

def Good (xs : List Pair) : Prop :=
  lc xs = rc xs ∧ ∀ k : Nat, rc (xs.take k) ≤ lc (xs.take k)

def mid : List Pair → List DyckStep
  | [] => []
  | (l,r)::xs => (if l then U else D)::(if r then D else U)::mid xs

def unmid : List DyckStep → List Pair
  | a::b::xs => (a == U,b == D)::unmid xs
  | _ => []

theorem mid_length (xs : List Pair) : (mid xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨l,r⟩; simp [mid,ih]; omega

theorem unmid_mid (xs : List Pair) : unmid (mid xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨l,r⟩
    cases l <;> cases r <;> simp [mid,unmid,ih]

theorem mid_unmid (ys : List DyckStep) (h : 2 ∣ ys.length) : mid (unmid ys) = ys := by
  induction ys using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp at h
  | cons_cons a b ys ih =>
    have h' : 2 ∣ ys.length := by
      simp only [List.length_cons] at h
      omega
    cases a <;> cases b <;> simp [mid,unmid,ih h']

theorem counts (xs : List Pair) :
    (mid xs).count U + rc xs = xs.length + lc xs ∧
    (mid xs).count D + lc xs = xs.length + rc xs := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    rcases p with ⟨l,r⟩
    rcases ih with ⟨hu,hd⟩
    cases l <;> cases r <;> simp [mid,lc,rc] at * <;> omega

theorem mid_take (xs : List Pair) (k : Nat) :
    (mid xs).take (2*k) = mid (xs.take k) := by
  induction xs generalizing k with
  | nil => simp [mid]
  | cons p xs ih =>
    rcases p with ⟨l,r⟩
    cases k with
    | zero => rfl
    | succ k =>
      rw [show 2*(k+1)=2*k+1+1 by omega]
      simp [mid,ih]

def full (xs : List Pair) : List DyckStep := U :: mid xs ++ [D]

theorem full_length (xs : List Pair) : (full xs).length = 2*(xs.length+1) := by
  simp [full,mid_length]; omega

theorem full_prefix (xs : List Pair) (k : Nat) (hk : k ≤ xs.length) :
    (full xs).take (2*k+1) = U :: mid (xs.take k) := by
  unfold full
  rw [List.take_append_of_le_length (by simp [mid_length]; omega)]
  rw [List.take_succ_cons, mid_take]

theorem prefix_odd_iff (xs : List Pair) (k : Nat) (hk : k ≤ xs.length) :
    ((full xs).take (2*k+1)).count D ≤ ((full xs).take (2*k+1)).count U
      ↔ rc (xs.take k) ≤ lc (xs.take k) := by
  rw [full_prefix xs k hk]
  have h := counts (xs.take k)
  simp
  omega

theorem prefix_odd_strict (xs : List Pair) (k : Nat) (hk : k ≤ xs.length)
    (h : rc (xs.take k) ≤ lc (xs.take k)) :
    ((full xs).take (2*k+1)).count D < ((full xs).take (2*k+1)).count U := by
  rw [full_prefix xs k hk]
  have hh := counts (xs.take k)
  simp
  omega

theorem full_balanced (xs : List Pair) :
    (full xs).count U = (full xs).count D ↔ lc xs = rc xs := by
  have h := counts xs
  simp [full,List.count_append]
  omega

theorem full_good (xs : List Pair) (h : Good xs) :
    ∀ i, ((full xs).take i).count D ≤ ((full xs).take i).count U := by
  intro i
  by_cases hi : (full xs).length ≤ i
  · rw [List.take_of_length_le hi, (full_balanced xs).2 h.1]
  · have hl := full_length xs
    by_cases h0 : i=0
    · simp [h0]
    · let k := (i-1)/2
      have hk : k ≤ xs.length := by dsimp [k]; omega
      have hs := prefix_odd_strict xs k hk (h.2 k)
      have he : i=2*k+1 ∨ i=(2*k+1)+1 := by dsimp [k]; omega
      rcases he with e|e
      · rw [e]; omega
      · rw [e, List.take_succ_eq_append_getElem (by omega)]
        cases (full xs)[2*k+1] <;> simp [List.count_append] <;> omega

def pack (xs : List Pair) (h : Good xs) : DyckWord :=
  ⟨full xs,(full_balanced xs).2 h.1,full_good xs h⟩

theorem pack_semilength (xs : List Pair) (h : Good xs) :
    (pack xs h).semilength = xs.length+1 := by
  have hp := (pack xs h).two_mul_semilength_eq_length
  change 2*(pack xs h).semilength = (full xs).length at hp
  rw [full_length] at hp
  omega

theorem good_of_full (xs : List Pair) (d : DyckWord) (hd : full xs = d.toList) : Good xs := by
  refine ⟨(full_balanced xs).1 (hd ▸ d.count_U_eq_count_D), ?_⟩
  intro k
  by_cases hk : k ≤ xs.length
  · apply (prefix_odd_iff xs k hk).1
    rw [hd]
    exact d.count_D_le_count_U _
  · rw [List.take_of_length_le (by omega), (full_balanced xs).1 (hd ▸ d.count_U_eq_count_D)]

abbrev Mask (n : Nat) := {xs : List Pair // xs.length = n ∧ Good xs}
abbrev DyckN (n : Nat) := {d : DyckWord // d.semilength = n+1}

def toDyck (n : Nat) (x : Mask n) : DyckN n :=
  ⟨pack x.val x.property.2, by rw [pack_semilength,x.property.1]⟩

theorem dyck_nonzero {n : Nat} (d : DyckN n) : d.val ≠ 0 := by
  intro h
  have hp := d.property
  rw [h,DyckWord.semilength_zero] at hp
  omega

def middle (d : DyckWord) : List DyckStep := d.toList.dropLast.tail

theorem middle_length {n : Nat} (d : DyckN n) : (middle d.val).length = 2*n := by
  have h := d.val.two_mul_semilength_eq_length
  rw [d.property] at h
  simp [middle,List.length_dropLast]
  omega

theorem rebuild {n : Nat} (d : DyckN n) :
    full (unmid (middle d.val)) = d.val.toList := by
  unfold full
  rw [mid_unmid _ ⟨n,middle_length d⟩]
  exact d.val.cons_tail_dropLast_concat (dyck_nonzero d)

def ofDyck (n : Nat) (d : DyckN n) : Mask n :=
  ⟨unmid (middle d.val), by
    constructor
    · have h := mid_length (unmid (middle d.val))
      rw [mid_unmid _ ⟨n,middle_length d⟩,middle_length d] at h
      omega
    · exact good_of_full _ d.val (rebuild d)⟩

theorem middle_full (xs : List Pair) : (full xs).dropLast.tail = mid xs := by
  change ((U :: mid xs) ++ [D]).dropLast.tail = mid xs
  rw [List.dropLast_concat]; rfl

def maskEquiv (n : Nat) : Mask n ≃ DyckN n where
  toFun := toDyck n
  invFun := ofDyck n
  left_inv x := by
    apply Subtype.ext
    change unmid ((full x.val).dropLast.tail) = x.val
    rw [middle_full,unmid_mid]
  right_inv d := by
    apply Subtype.ext
    apply DyckWord.ext
    exact rebuild d

noncomputable instance (n : Nat) : Fintype (Mask n) :=
  Fintype.ofEquiv (DyckN n) (maskEquiv n).symm

theorem card_all (n : Nat) : Fintype.card (Mask n) = catalan (n+1) := by
  rw [Fintype.card_congr (maskEquiv n)]
  exact DyckWord.card_dyckWord_semilength_eq_catalan (n+1)

theorem empty_masks_good (n : Nat) : Good (List.replicate n (false,false)) := by
  constructor
  · induction n with
    | zero => rfl
    | succ n ih => simpa [lc,rc,List.replicate_succ] using ih
  · intro k
    rw [List.take_replicate]
    generalize min k n = m
    induction m with
    | zero => decide
    | succ m ih => simpa [lc,rc,List.replicate_succ] using ih

def emptyMask (n : Nat) : Mask n :=
  ⟨List.replicate n (false,false), by simp, empty_masks_good n⟩

abbrev NonemptyMask (n : Nat) := {x : Mask n // x ≠ emptyMask n}

noncomputable instance (n : Nat) : Fintype (NonemptyMask n) := by
  classical
  exact Fintype.ofFinite _

theorem card_nonempty (n : Nat) : Fintype.card (NonemptyMask n) = catalan (n+1)-1 := by
  classical
  rw [← card_all n]
  letI : Fintype {x : Mask n // x = emptyMask n} := Fintype.ofFinite _
  exact (Fintype.card_subtype_compl (fun x : Mask n => x = emptyMask n)).trans
    (by rw [Fintype.card_subtype_eq])

theorem paperIII_cardinality (n : Nat) :
    Fintype.card (NonemptyMask n) = (n+1).centralBinom/(n+2)-1 := by
  rw [card_nonempty,catalan_eq_centralBinom_div]

#print axioms mid_unmid
#print axioms full_good
#print axioms good_of_full
#print axioms maskEquiv
#print axioms card_all
#print axioms card_nonempty
#print axioms paperIII_cardinality
end ATG.PaperIIICatalan
