import PaperIIICatalan
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Forall2

namespace ATG.PaperIIICatalan

def pos (p : Pair → Bool) : List Pair → List Nat
  | [] => []
  | x::xs =>
    let rest := (pos p xs).map Nat.succ
    if p x then 0::rest else rest

theorem pos_length (p : Pair → Bool) (xs : List Pair) :
    (pos p xs).length = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [pos,h,ih]

theorem pos_sorted (p : Pair → Bool) (xs : List Pair) :
    (pos p xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [pos]
  | cons x xs ih =>
    have hm : ((pos p xs).map Nat.succ).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact ih.imp (fun h => Nat.succ_lt_succ h)
    cases h : p x
    · simpa [pos,h] using hm
    · simp only [pos,h,if_true,List.pairwise_cons]
      refine ⟨?_,hm⟩
      intro a ha
      rcases List.mem_map.1 ha with ⟨b,_,rfl⟩
      omega

theorem pos_mem (p : Pair → Bool) (xs : List Pair) (i : Nat) :
    i ∈ pos p xs ↔ (xs[i]?.map p = some true) := by
  induction xs generalizing i with
  | nil => simp [pos]
  | cons x xs ih =>
    cases i with
    | zero => cases h : p x <;> simp [pos,h,List.mem_map]
    | succ i =>
      have hm : i+1 ∈ (pos p xs).map Nat.succ ↔ i ∈ pos p xs := by
        simp [List.mem_map,Nat.succ_eq_add_one]
      cases h : p x <;> simp [pos,h,hm,ih]

theorem pos_bound (p : Pair → Bool) (xs : List Pair) {i : Nat} (hi : i ∈ pos p xs) :
    i < xs.length := by
  by_contra hh
  rw [pos_mem,List.getElem?_eq_none (by omega)] at hi
  simp at hi

theorem pos_prefix (p : Pair → Bool) (xs : List Pair) (k : Nat) :
    ((pos p xs).filter (fun i => decide (i<k))).length = (xs.take k).countP p := by
  induction xs generalizing k with
  | nil => simp [pos]
  | cons x xs ih =>
    cases k with
    | zero => simp [pos]
    | succ k =>
      have he : ((pos p xs).map Nat.succ).filter (fun i => decide (i<k+1)) =
          ((pos p xs).filter (fun i => decide (i<k))).map Nat.succ := by
        rw [List.filter_map]
        have hf : (fun i : Nat => decide (i<k+1)) ∘ Nat.succ = (fun i : Nat => decide (i<k)) := by
          funext i
          simp
        rw [hf]
      cases h : p x <;> simp [pos,h,he,ih]

def belowCount (l : List Nat) (k : Nat) : Nat :=
  (l.filter (fun i => decide (i<k))).length

theorem belowCount_cons (a : Nat) (l : List Nat) (k : Nat) :
    belowCount (a::l) k = belowCount l k + if a<k then 1 else 0 := by
  by_cases h : a<k <;> simp [belowCount,h]

theorem belowCount_zero {a k : Nat} {l : List Nat}
    (ha : k≤a) (hs : ∀ b ∈ l, a < b) : belowCount l k = 0 := by
  unfold belowCount
  have hz : l.filter (fun i => decide (i<k)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro b hb
    have := hs b hb
    simp
    omega
  simp [hz]

theorem sorted_prefix_iff (L R : List Nat)
    (hL : L.Pairwise (· < ·)) (hR : R.Pairwise (· < ·))
    (hl : L.length = R.length) :
    (∀ k, belowCount R k ≤ belowCount L k) ↔ List.Forall₂ (· ≤ ·) L R := by
  induction L generalizing R with
  | nil =>
    have : R=[] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
    subst R
    simp [belowCount]
  | cons l L ih =>
    cases R with
    | nil => simp at hl
    | cons r R =>
      rw [List.pairwise_cons] at hL hR
      have hh : L.length = R.length := by simpa using hl
      rw [List.forall₂_cons]
      constructor
      · intro h
        have hle : l≤r := by
          by_contra hc
          have hk := h (r+1)
          rw [belowCount_cons,belowCount_cons,
            belowCount_zero (a:=l) (by omega) hL.1] at hk
          simp [show r+1>r by omega,show ¬ l<r+1 by omega] at hk
        refine ⟨hle,(ih R hL.2 hR.2 hh).1 ?_⟩
        intro k
        by_cases hk : r<k
        · have h' := h k
          rw [belowCount_cons,belowCount_cons] at h'
          simp [hk,show l<k by omega] at h'
          exact h'
        · rw [belowCount_zero (a:=r) (by omega) hR.1]
          omega
      · rintro ⟨hle,ht⟩ k
        have hh' := (ih R hL.2 hR.2 hh).2 ht k
        rw [belowCount_cons,belowCount_cons]
        by_cases hr : r<k
        · simp [hr,show l<k by omega,hh']
        · simp [hr]; omega

theorem good_iff_sorted_match (xs : List Pair) :
    Good xs ↔ List.Forall₂ (· ≤ ·) (pos Prod.fst xs) (pos Prod.snd xs) := by
  constructor
  · intro h
    apply (sorted_prefix_iff _ _ (pos_sorted _ _) (pos_sorted _ _) (by
      rw [pos_length,pos_length]; exact h.1)).1
    intro k
    simp only [belowCount,pos_prefix]
    exact h.2 k
  · intro h
    have he := h.length_eq
    refine ⟨by rw [pos_length,pos_length] at he; exact he,?_⟩
    intro k
    have hp := (sorted_prefix_iff _ _ (pos_sorted _ _) (pos_sorted _ _) he).2 h k
    simpa [belowCount,pos_prefix] using hp

structure Endpoints (n : Nat) where
  L : List Nat
  R : List Nat
  Lsort : L.Pairwise (· < ·)
  Rsort : R.Pairwise (· < ·)
  Lbound : ∀ l∈L, l<n
  Rbound : ∀ r∈R, r<n
  matchLR : List.Forall₂ (· ≤ ·) L R

def toEndpoints (n : Nat) (x : Mask n) : Endpoints n :=
  ⟨pos Prod.fst x.val,pos Prod.snd x.val,pos_sorted _ _,pos_sorted _ _,
    fun _ h => x.property.1 ▸ pos_bound _ _ h,
    fun _ h => x.property.1 ▸ pos_bound _ _ h,
    (good_iff_sorted_match _).1 x.property.2⟩

def fromEndpointsRaw (n : Nat) (x : Endpoints n) : List Pair :=
  List.ofFn (fun i : Fin n => (decide (i.val ∈ x.L),decide (i.val ∈ x.R)))

theorem raw_pos_L (n : Nat) (x : Endpoints n) :
    pos Prod.fst (fromEndpointsRaw n x) = x.L := by
  apply (pos_sorted _ _).eq_of_mem_iff x.Lsort
  intro a
  rw [pos_mem]
  by_cases ha : a<n
  · simp [fromEndpointsRaw,ha]
  · simp [fromEndpointsRaw,ha,show a ∉ x.L from fun h => ha (x.Lbound a h)]

theorem raw_pos_R (n : Nat) (x : Endpoints n) :
    pos Prod.snd (fromEndpointsRaw n x) = x.R := by
  apply (pos_sorted _ _).eq_of_mem_iff x.Rsort
  intro a
  rw [pos_mem]
  by_cases ha : a<n
  · simp [fromEndpointsRaw,ha]
  · simp [fromEndpointsRaw,ha,show a ∉ x.R from fun h => ha (x.Rbound a h)]

def fromEndpoints (n : Nat) (x : Endpoints n) : Mask n :=
  ⟨fromEndpointsRaw n x, by
    constructor
    · simp [fromEndpointsRaw]
    · rw [good_iff_sorted_match,raw_pos_L,raw_pos_R]
      exact x.matchLR⟩

theorem mask_restore (n : Nat) (x : Mask n) :
    fromEndpointsRaw n (toEndpoints n x) = x.val := by
  apply List.ext_getElem
  · simp [fromEndpointsRaw,x.property.1]
  · intro i h₁ h₂
    have hi : i<n := x.property.1 ▸ h₂
    simp only [fromEndpointsRaw,List.getElem_ofFn,toEndpoints,pos_mem,List.getElem?_eq_getElem h₂,
      Option.map_some,Option.some.injEq]
    cases x.val[i] <;> rename_i a b
    cases a <;> cases b <;> simp

@[ext] theorem Endpoints.ext' {n : Nat} {x y : Endpoints n}
    (hl : x.L=y.L) (hr : x.R=y.R) : x=y := by
  cases x; cases y; simp_all

def endpointEquiv (n : Nat) : Mask n ≃ Endpoints n where
  toFun := toEndpoints n
  invFun := fromEndpoints n
  left_inv x := Subtype.ext (mask_restore n x)
  right_inv x := by
    apply Endpoints.ext'
    · exact raw_pos_L n x
    · exact raw_pos_R n x

theorem empty_pos (p : Pair → Bool) (h : p (false,false)=false) (n : Nat) :
    pos p (List.replicate n (false,false)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,pos,h,ih]

theorem nonempty_iff (n : Nat) (x : Mask n) :
    x ≠ emptyMask n ↔ (toEndpoints n x).L ≠ [] := by
  constructor
  · intro h he
    have hr : (toEndpoints n x).R=[] := by
      apply List.length_eq_zero_iff.1
      have hh := (toEndpoints n x).matchLR.length_eq
      simp [he] at hh
      omega
    have hc : toEndpoints n x = toEndpoints n (emptyMask n) := by
      apply Endpoints.ext'
      · rw [he]; exact (empty_pos _ rfl n).symm
      · rw [hr]; exact (empty_pos _ rfl n).symm
    exact h ((endpointEquiv n).injective hc)
  · intro h he
    subst x
    exact h (empty_pos _ rfl n)

abbrev NonemptyEndpoints (n : Nat) := {x : Endpoints n // x.L ≠ []}

def nonemptyEndpointEquiv (n : Nat) : NonemptyMask n ≃ NonemptyEndpoints n where
  toFun x := ⟨toEndpoints n x.val,(nonempty_iff n x.val).1 x.property⟩
  invFun x := ⟨fromEndpoints n x.val,(nonempty_iff n _).2 (by
    change pos Prod.fst (fromEndpointsRaw n x.val) ≠ []
    rw [raw_pos_L]
    exact x.property)⟩
  left_inv x := Subtype.ext ((endpointEquiv n).left_inv x.val)
  right_inv x := Subtype.ext ((endpointEquiv n).right_inv x.val)

noncomputable instance (n : Nat) : Fintype (NonemptyEndpoints n) :=
  Fintype.ofEquiv (NonemptyMask n) (nonemptyEndpointEquiv n)

theorem card_sorted_endpoint_antichains (n : Nat) :
    Fintype.card (NonemptyEndpoints n) = catalan (n+1)-1 := by
  rw [← Fintype.card_congr (nonemptyEndpointEquiv n), card_nonempty]

#print axioms sorted_prefix_iff
#print axioms endpointEquiv
#print axioms nonemptyEndpointEquiv
#print axioms card_sorted_endpoint_antichains
end ATG.PaperIIICatalan
